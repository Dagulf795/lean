import Conjecture30.Operations

/-!
# Colourings

* `noExt` : a small backtracking search certifying that a partial 4-colouring does not extend,
  together with its soundness proof `noExt_sound`.  It is evaluated by the Lean kernel (`decide`),
  so no external solver or compiler is trusted.
* `MarkedGraph.bichromaticForbidding_of_noExt` : the resulting criterion for being
  bichromatic-forbidding.
* `opB_bichromaticForbidding` : Operation B preserves being bichromatic-forbidding (one direction
  of Lemma 28 of Dvořák–Lidický–Mohar).
-/

open Finset Sum

namespace Conjecture30

/-! ### A verified search for colouring extensions -/

section Search

variable {V : Type*}

/-- Colouring `v` with `col` clashes with an already coloured neighbour. -/
def conflict (adj : V → V → Bool) (v : V) (col : Fin 4) (asg : List (V × Fin 4)) : Bool :=
  asg.any fun p => adj v p.1 && p.2 == col

/-- `noExt adj vs asg = true` certifies that the partial colouring `asg` cannot be extended to a
proper 4-colouring: the vertices in `vs` are tried one after the other with all four colours. -/
def noExt (adj : V → V → Bool) : List V → List (V × Fin 4) → Bool
  | [], _ => false
  | v :: vs, asg =>
    (List.finRange 4).all fun col => conflict adj v col asg || noExt adj vs ((v, col) :: asg)

/-- Soundness of the search: if a proper colouring `c` agrees with the partial colouring `asg`,
the search cannot report that `asg` has no extension. -/
theorem noExt_sound (adj : V → V → Bool) (c : V → Fin 4)
    (hc : ∀ u w, adj u w = true → c u ≠ c w) :
    ∀ (vs : List V) (asg : List (V × Fin 4)), (∀ p ∈ asg, c p.1 = p.2) →
      noExt adj vs asg = false := by
  intro vs
  induction vs with
  | nil => intro asg _; rfl
  | cons v vs ih =>
    intro asg hasg
    have h1 : conflict adj v (c v) asg = false := by
      unfold conflict
      rw [List.any_eq_false]
      intro p hp
      simp only [Bool.and_eq_true, beq_iff_eq, not_and]
      intro hadj hcol
      exact hc v p.1 hadj (by rw [hasg p hp, hcol])
    have h2 : noExt adj vs ((v, c v) :: asg) = false := ih _ (by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · rfl
      · exact hasg p hp)
    by_contra h
    rw [Bool.not_eq_false] at h
    unfold noExt at h
    rw [List.all_eq_true] at h
    have := h (c v) (List.mem_finRange _)
    simp [h1, h2] at this

end Search

namespace MarkedGraph

/-- A marked graph is bichromatic-forbidding as soon as the search certifies that no bichromatic
precolouring `a, b, a, b` (with `a ≠ b`) of the marked cycle extends along the vertex list `vs`. -/
theorem bichromaticForbidding_of_noExt (C : MarkedGraph) (vs : List C.V)
    (h : ∀ a b : Fin 4, a ≠ b →
      noExt (fun x y => decide (C.G.Adj x y)) vs
        [(C.outer 0, a), (C.outer 1, b), (C.outer 2, a), (C.outer 3, b)] = true) :
    C.BichromaticForbidding := by
  rintro c ⟨h02, h13⟩
  have h01 : C.G.Adj (C.outer 0) (C.outer 1) := C.outer_adj 0
  have hab : c (C.outer 0) ≠ c (C.outer 1) := c.valid h01
  have := noExt_sound (fun x y => decide (C.G.Adj x y)) c
    (fun u w huw => c.valid (by simpa using huw)) vs
    [(C.outer 0, c (C.outer 0)), (C.outer 1, c (C.outer 1)), (C.outer 2, c (C.outer 0)),
      (C.outer 3, c (C.outer 1))]
    (by simp [h02, h13])
  rw [h _ _ hab] at this
  exact absurd this (by simp)

end MarkedGraph

/-! ### Operation B preserves being bichromatic-forbidding -/

/-- If four colours `x₀, x₁, x₂, x₃` around a 4-cycle all avoid two distinct colours `A, B`,
they alternate. -/
theorem fin4_alternate : ∀ A B x₀ x₁ x₂ x₃ : Fin 4, A ≠ B → x₀ ≠ A → x₀ ≠ B → x₁ ≠ A → x₁ ≠ B →
    x₂ ≠ A → x₂ ≠ B → x₃ ≠ A → x₃ ≠ B → x₀ ≠ x₁ → x₁ ≠ x₂ → x₂ ≠ x₃ →
    x₀ = x₂ ∧ x₁ = x₃ := by
  decide

/-- **Lemma 28, colouring part.**  If `X` is bichromatic-forbidding, so is `opB X`: a 4-colouring
of `opB X` that is bichromatic on the new cycle uses only the two other colours on the old cycle,
hence restricts to a bichromatic colouring of `X`. -/
theorem opB_bichromaticForbidding {X : MarkedGraph} (h : X.BichromaticForbidding) :
    (opB X).BichromaticForbidding := by
  rintro c ⟨h02, h13⟩
  have h02' : c (inr 0) = c (inr 2) := h02
  have h13' : c (inr 1) = c (inr 3) := h13
  let c' : X.G.Coloring (Fin 4) :=
    SimpleGraph.Coloring.mk (fun a => c (inl a)) (fun {a b} hab =>
      c.valid (show (opB X).G.Adj (inl a) (inl b) from hab))
  apply h c'
  show c (inl (X.outer 0)) = c (inl (X.outer 2)) ∧ c (inl (X.outer 1)) = c (inl (X.outer 3))
  have hAB : c (inr 0) ≠ c (inr 1) :=
    c.valid (show (opB X).G.Adj (inr 0) (inr 1) from Or.inl rfl)
  -- `vᵢ` is adjacent to `uᵢ` and to `uᵢ₋₁`
  have n00 : c (inl (X.outer 0)) ≠ c (inr 0) :=
    c.valid (show (opB X).G.Adj (inl (X.outer 0)) (inr 0) from Or.inl rfl)
  have n03 : c (inl (X.outer 0)) ≠ c (inr 3) :=
    c.valid (show (opB X).G.Adj (inl (X.outer 0)) (inr 3) from Or.inr rfl)
  have n11 : c (inl (X.outer 1)) ≠ c (inr 1) :=
    c.valid (show (opB X).G.Adj (inl (X.outer 1)) (inr 1) from Or.inl rfl)
  have n10 : c (inl (X.outer 1)) ≠ c (inr 0) :=
    c.valid (show (opB X).G.Adj (inl (X.outer 1)) (inr 0) from Or.inr rfl)
  have n22 : c (inl (X.outer 2)) ≠ c (inr 2) :=
    c.valid (show (opB X).G.Adj (inl (X.outer 2)) (inr 2) from Or.inl rfl)
  have n21 : c (inl (X.outer 2)) ≠ c (inr 1) :=
    c.valid (show (opB X).G.Adj (inl (X.outer 2)) (inr 1) from Or.inr rfl)
  have n33 : c (inl (X.outer 3)) ≠ c (inr 3) :=
    c.valid (show (opB X).G.Adj (inl (X.outer 3)) (inr 3) from Or.inl rfl)
  have n32 : c (inl (X.outer 3)) ≠ c (inr 2) :=
    c.valid (show (opB X).G.Adj (inl (X.outer 3)) (inr 2) from Or.inr rfl)
  have e01 : c (inl (X.outer 0)) ≠ c (inl (X.outer 1)) :=
    c.valid (show (opB X).G.Adj (inl (X.outer 0)) (inl (X.outer 1)) from X.outer_adj 0)
  have e12 : c (inl (X.outer 1)) ≠ c (inl (X.outer 2)) :=
    c.valid (show (opB X).G.Adj (inl (X.outer 1)) (inl (X.outer 2)) from X.outer_adj 1)
  have e23 : c (inl (X.outer 2)) ≠ c (inl (X.outer 3)) :=
    c.valid (show (opB X).G.Adj (inl (X.outer 2)) (inl (X.outer 3)) from X.outer_adj 2)
  rw [← h13'] at n03 n33
  rw [← h02'] at n22 n32
  exact fin4_alternate _ _ _ _ _ _ hAB n00 n03 n10 n11 n22 n21 n32 n33 e01 e12 e23

end Conjecture30
