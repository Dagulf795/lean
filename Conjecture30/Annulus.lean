import Conjecture30.Seed

/-!
# The four-to-five annulus (Operation D)

* `MarkedGraph5` : a finite simple graph with a marked 5-cycle `v₁v₂v₃v₄v₅`;
* `MarkedGraph5.PairedForbidding` : no proper 4-colouring `φ` has `φ(v₁) = φ(v₄)` and
  `φ(v₂) = φ(v₅)`;
* `opD F` : the marked graph obtained by gluing the annulus `𝒜` of Section 5 onto `F`;
* `opD_bichromaticForbidding_iff` : **Lemma 11 (annulus transfer)**;
* `opD_not_generated` : no graph of the form `opD F` can be obtained from the diamond by
  Operations A, B, C;
* `K`, `K_pairedForbidding`, `opD_K_iso_M` : the pentagonal core of `M` (Propositions 11 and 12).
-/

open Finset Sum

namespace Conjecture30

open MarkedGraph

/-- A finite simple graph together with a marked 5-cycle `outer 0, …, outer 4`. -/
structure MarkedGraph5 where
  /-- The vertex type. -/
  V : Type
  [instFintype : Fintype V]
  [instDecEq : DecidableEq V]
  /-- The underlying simple graph. -/
  G : SimpleGraph V
  [instDecAdj : DecidableRel G.Adj]
  /-- The five vertices of the marked cycle, in cyclic order. -/
  outer : Fin 5 → V
  outer_injective : Function.Injective outer
  outer_adj : ∀ i, G.Adj (outer i) (outer (i + 1))

attribute [instance] MarkedGraph5.instFintype MarkedGraph5.instDecEq MarkedGraph5.instDecAdj

namespace MarkedGraph5

variable (F : MarkedGraph5)

/-- `F` is *paired-forbidding* if no proper 4-colouring `φ` of `F` has `φ(v₁) = φ(v₄)` and
`φ(v₂) = φ(v₅)` on the marked 5-cycle `v₁v₂v₃v₄v₅`. -/
def PairedForbidding : Prop :=
  ∀ c : F.G.Coloring (Fin 4), ¬ (c (F.outer 0) = c (F.outer 3) ∧ c (F.outer 1) = c (F.outer 4))

theorem outer_ne {i j : Fin 5} (h : i ≠ j) : F.outer i ≠ F.outer j :=
  fun e => h (F.outer_injective e)

end MarkedGraph5

/-! ### The annulus -/

/-- The four new vertices `u₁, u₂, u₃, u₄` of the annulus. -/
inductive NewD
  | u1 | u2 | u3 | u4
  deriving DecidableEq

instance : Fintype NewD := ⟨{.u1, .u2, .u3, .u4}, fun n => by cases n <;> simp⟩

/-- The 4-cycle `u₁u₂u₃u₄`. -/
def cycleDAdj : NewD → NewD → Bool
  | .u1, .u2 => true
  | .u2, .u1 => true
  | .u2, .u3 => true
  | .u3, .u2 => true
  | .u3, .u4 => true
  | .u4, .u3 => true
  | .u4, .u1 => true
  | .u1, .u4 => true
  | _, _ => false

/-- The 4-cycle `u₁u₂u₃u₄` as a graph. -/
def cycleD : SimpleGraph NewD where
  Adj a b := cycleDAdj a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel cycleD.Adj := fun a b => inferInstanceAs (Decidable (cycleDAdj a b = true))

theorem card_filter_newD (p : NewD → Prop) [DecidablePred p] :
    (univ.filter p).card = (if p .u1 then 1 else 0) + (if p .u2 then 1 else 0)
      + (if p .u3 then 1 else 0) + (if p .u4 then 1 else 0) := by
  rw [card_filter]
  show ∑ n ∈ ({.u1, .u2, .u3, .u4} : Finset NewD), (if p n then 1 else 0) = _
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  omega

variable (F : MarkedGraph5)

/-- The nine cross-edges of the annulus `𝒜`:
`u₁v₄, u₁v₅`; `u₂v₂, u₂v₃, u₂v₄`; `u₃v₁, u₃v₂`; `u₄v₁, u₄v₅`. -/
def attD : NewD → F.V → Prop
  | .u1, a => a = F.outer 3 ∨ a = F.outer 4
  | .u2, a => a = F.outer 1 ∨ a = F.outer 2 ∨ a = F.outer 3
  | .u3, a => a = F.outer 0 ∨ a = F.outer 1
  | .u4, a => a = F.outer 0 ∨ a = F.outer 4

instance (n : NewD) (a : F.V) : Decidable (attD F n a) := by
  cases n <;> unfold attD <;> infer_instance

/-- **Operation D**: glue the four-to-five annulus `𝒜` onto `F` along its marked 5-cycle.  The
new 4-cycle `u₁u₂u₃u₄` becomes the marked cycle. -/
@[reducible] def opD : MarkedGraph where
  V := F.V ⊕ NewD
  G := glue F.G cycleD (attD F)
  outer := ![inr .u1, inr .u2, inr .u3, inr .u4]
  outer_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  outer_adj := by
    intro i
    fin_cases i <;> rfl

/-! ### The outer signature of `opD F` -/

theorem cycleD_degree (n : NewD) : cycleD.degree n = 2 := by
  rw [degree_eq_card_filter]
  revert n
  decide

theorem opD_outerDeg_zero : (opD F).outerDeg 0 = 4 := by
  show (glue F.G cycleD (attD F)).degree (inr .u1) = 4
  rw [glue_degree_inr, cycleD_degree]
  have : (univ.filter fun a => attD F .u1 a).card = 2 :=
    card_filter_eq_two (F.outer_ne (by decide))
  omega

theorem opD_outerDeg_one : (opD F).outerDeg 1 = 5 := by
  show (glue F.G cycleD (attD F)).degree (inr .u2) = 5
  rw [glue_degree_inr, cycleD_degree]
  have : (univ.filter fun a => attD F .u2 a).card = 3 :=
    card_filter_eq_three (F.outer_ne (by decide)) (F.outer_ne (by decide))
      (F.outer_ne (by decide))
  omega

theorem opD_outerDeg_two : (opD F).outerDeg 2 = 4 := by
  show (glue F.G cycleD (attD F)).degree (inr .u3) = 4
  rw [glue_degree_inr, cycleD_degree]
  have : (univ.filter fun a => attD F .u3 a).card = 2 :=
    card_filter_eq_two (F.outer_ne (by decide))
  omega

theorem opD_outerDeg_three : (opD F).outerDeg 3 = 4 := by
  show (glue F.G cycleD (attD F)).degree (inr .u4) = 4
  rw [glue_degree_inr, cycleD_degree]
  have : (univ.filter fun a => attD F .u4 a).card = 2 :=
    card_filter_eq_two (F.outer_ne (by decide))
  omega

/-- The outer vertices of `opD F` have degrees `4, 5, 4, 4`: the fingerprint of the annulus. -/
theorem opD_hasSignature : (opD F).HasSignature4445 := by
  refine ⟨1, opD_outerDeg_one F, fun j hj => ?_⟩
  fin_cases j
  · exact opD_outerDeg_zero F
  · exact absurd rfl hj
  · exact opD_outerDeg_two F
  · exact opD_outerDeg_three F

/-- No graph obtained by gluing the annulus onto a graph with a marked 5-cycle can be obtained
from the diamond by Operations A, B, C. -/
theorem opD_not_generated : ¬ Generated (opD F) := not_generated_of_signature (opD_hasSignature F)

/-! ### Lemma 11: the annulus transfer -/

/-- Four colours on `v₁, v₂, v₄, v₅` that avoid two distinct colours `A, B` and are proper along
`v₁v₂`, `v₄v₅`, `v₅v₁` form a paired pattern. -/
theorem fin4_paired : ∀ A B x₀ x₁ x₃ x₄ : Fin 4, A ≠ B → x₀ ≠ A → x₀ ≠ B → x₁ ≠ A → x₁ ≠ B →
    x₃ ≠ A → x₃ ≠ B → x₄ ≠ A → x₄ ≠ B → x₀ ≠ x₁ → x₃ ≠ x₄ → x₄ ≠ x₀ →
    x₀ = x₃ ∧ x₁ = x₄ := by
  decide

/-- Three distinct colours leave a fourth one. -/
theorem fin4_fourth : ∀ A C D : Fin 4, ∃ B : Fin 4, B ≠ A ∧ B ≠ C ∧ B ≠ D := by decide

/-- **Lemma 11 (annulus transfer).**  The graph obtained by gluing the annulus onto `F` has a
proper 4-colouring that is bichromatic on the outer 4-cycle if and only if `F` has a proper
4-colouring that is paired on its 5-cycle.  Equivalently: -/
theorem opD_bichromaticForbidding_iff : (opD F).BichromaticForbidding ↔ F.PairedForbidding := by
  constructor
  · -- a paired colouring of `F` extends to a bichromatic colouring of `opD F`
    intro h c ⟨h03, h14⟩
    have hCD : c (F.outer 0) ≠ c (F.outer 1) := c.valid (F.outer_adj 0)
    have hDA : c (F.outer 1) ≠ c (F.outer 2) := c.valid (F.outer_adj 1)
    have hAC : c (F.outer 2) ≠ c (F.outer 3) := c.valid (F.outer_adj 2)
    obtain ⟨B, hBA, hBC, hBD⟩ := fin4_fourth (c (F.outer 2)) (c (F.outer 0)) (c (F.outer 1))
    let col : NewD → Fin 4
      | .u1 => c (F.outer 2)
      | .u2 => B
      | .u3 => c (F.outer 2)
      | .u4 => B
    let c' : (opD F).G.Coloring (Fin 4) :=
      SimpleGraph.Coloring.mk (fun x => Sum.elim c col x) (by
        rintro (a | n) (b | m) hadj
        · exact c.valid hadj
        · have hadj' : attD F m a := hadj
          cases m
          · rcases hadj' with rfl | rfl
            · exact fun h => hAC h.symm
            · show c (F.outer 4) ≠ c (F.outer 2)
              rw [← h14]; exact hDA
          · rcases hadj' with rfl | rfl | rfl
            · exact fun h => hBD h.symm
            · exact fun h => hBA h.symm
            · show c (F.outer 3) ≠ B
              rw [← h03]; exact fun h => hBC h.symm
          · rcases hadj' with rfl | rfl
            · show c (F.outer 0) ≠ c (F.outer 2)
              rw [h03]; exact fun h => hAC h.symm
            · exact hDA
          · rcases hadj' with rfl | rfl
            · exact fun h => hBC h.symm
            · show c (F.outer 4) ≠ B
              rw [← h14]; exact fun h => hBD h.symm
        · have hadj' : attD F n b := hadj
          cases n
          · rcases hadj' with rfl | rfl
            · exact hAC
            · show c (F.outer 2) ≠ c (F.outer 4)
              rw [← h14]; exact fun h => hDA h.symm
          · rcases hadj' with rfl | rfl | rfl
            · exact hBD
            · exact hBA
            · show B ≠ c (F.outer 3)
              rw [← h03]; exact hBC
          · rcases hadj' with rfl | rfl
            · show c (F.outer 2) ≠ c (F.outer 0)
              rw [h03]; exact hAC
            · exact fun h => hDA h.symm
          · rcases hadj' with rfl | rfl
            · exact hBC
            · show B ≠ c (F.outer 4)
              rw [← h14]; exact hBD
        · have hadj' : cycleDAdj n m = true := hadj
          cases n <;> cases m <;> first
            | exact absurd hadj' (by decide)
            | exact hBA
            | exact fun h => hBA h.symm)
    exact h c' ⟨rfl, rfl⟩
  · -- a bichromatic colouring of `opD F` restricts to a paired colouring of `F`
    intro h c ⟨h02, h13⟩
    have h02' : c (inr .u1) = c (inr .u3) := h02
    have h13' : c (inr .u2) = c (inr .u4) := h13
    let c' : F.G.Coloring (Fin 4) :=
      SimpleGraph.Coloring.mk (fun a => c (inl a)) (fun {a b} hab =>
        c.valid (show (opD F).G.Adj (inl a) (inl b) from hab))
    apply h c'
    show c (inl (F.outer 0)) = c (inl (F.outer 3)) ∧ c (inl (F.outer 1)) = c (inl (F.outer 4))
    have hAB : c (inr .u1) ≠ c (inr .u2) :=
      c.valid (show (opD F).G.Adj (inr .u1) (inr .u2) from rfl)
    have a03 : c (inl (F.outer 0)) ≠ c (inr .u3) :=
      c.valid (show attD F .u3 (F.outer 0) from Or.inl rfl)
    have a04 : c (inl (F.outer 0)) ≠ c (inr .u4) :=
      c.valid (show attD F .u4 (F.outer 0) from Or.inl rfl)
    have a12 : c (inl (F.outer 1)) ≠ c (inr .u2) :=
      c.valid (show attD F .u2 (F.outer 1) from Or.inl rfl)
    have a13 : c (inl (F.outer 1)) ≠ c (inr .u3) :=
      c.valid (show attD F .u3 (F.outer 1) from Or.inr rfl)
    have a31 : c (inl (F.outer 3)) ≠ c (inr .u1) :=
      c.valid (show attD F .u1 (F.outer 3) from Or.inl rfl)
    have a32 : c (inl (F.outer 3)) ≠ c (inr .u2) :=
      c.valid (show attD F .u2 (F.outer 3) from Or.inr (Or.inr rfl))
    have a41 : c (inl (F.outer 4)) ≠ c (inr .u1) :=
      c.valid (show attD F .u1 (F.outer 4) from Or.inr rfl)
    have a44 : c (inl (F.outer 4)) ≠ c (inr .u4) :=
      c.valid (show attD F .u4 (F.outer 4) from Or.inr rfl)
    have e01 : c (inl (F.outer 0)) ≠ c (inl (F.outer 1)) :=
      c.valid (show (opD F).G.Adj (inl (F.outer 0)) (inl (F.outer 1)) from F.outer_adj 0)
    have e34 : c (inl (F.outer 3)) ≠ c (inl (F.outer 4)) :=
      c.valid (show (opD F).G.Adj (inl (F.outer 3)) (inl (F.outer 4)) from F.outer_adj 3)
    have e40 : c (inl (F.outer 4)) ≠ c (inl (F.outer 0)) :=
      c.valid (show (opD F).G.Adj (inl (F.outer 4)) (inl (F.outer 0)) from F.outer_adj 4)
    rw [← h02'] at a03 a13
    rw [← h13'] at a04 a44
    exact fin4_paired _ _ _ _ _ _ hAB a03 a04 a13 a12 a31 a32 a41 a44 e01 e34 e40

/-- Gluing the annulus onto a paired-forbidding graph gives a bichromatic-forbidding graph that
cannot be obtained from the diamond: the mechanism behind every counterexample on at most 21
vertices. -/
theorem opD_counterexample (h : F.PairedForbidding) :
    (opD F).BichromaticForbidding ∧ ¬ Generated (opD F) :=
  ⟨(opD_bichromaticForbidding_iff F).2 h, opD_not_generated F⟩

/-! ### The pentagonal core of `M` -/

namespace MarkedGraph5

/-- A graph with a marked 5-cycle is paired-forbidding as soon as the search certifies that no
paired precolouring `a, b, e, a, b` of the marked cycle extends along the vertex list `vs`. -/
theorem pairedForbidding_of_noExt (F : MarkedGraph5) (vs : List F.V)
    (h : ∀ a b e : Fin 4, a ≠ b → b ≠ e → e ≠ a →
      noExt (fun x y => decide (F.G.Adj x y)) vs
        [(F.outer 0, a), (F.outer 1, b), (F.outer 2, e), (F.outer 3, a), (F.outer 4, b)] = true) :
    F.PairedForbidding := by
  rintro c ⟨h03, h14⟩
  have h01 : c (F.outer 0) ≠ c (F.outer 1) := c.valid (F.outer_adj 0)
  have h12 : c (F.outer 1) ≠ c (F.outer 2) := c.valid (F.outer_adj 1)
  have h23 : c (F.outer 2) ≠ c (F.outer 3) := c.valid (F.outer_adj 2)
  have h20 : c (F.outer 2) ≠ c (F.outer 0) := by rw [h03]; exact h23
  have := noExt_sound (fun x y => decide (F.G.Adj x y)) c
    (fun u w huw => c.valid (by simpa using huw)) vs
    [(F.outer 0, c (F.outer 0)), (F.outer 1, c (F.outer 1)), (F.outer 2, c (F.outer 2)),
      (F.outer 3, c (F.outer 0)), (F.outer 4, c (F.outer 1))]
    (by simp [h03, h14])
  rw [h _ _ _ h01 h12 h20] at this
  exact absurd this (by simp)

end MarkedGraph5

/-- Neighbour lists of the pentagonal core `K = M - {0, 1, 2, 3}`; vertex `x` of `M` is vertex
`x - 4` of `K`. -/
def K.nbrs : List (List (Fin 15)) :=
  [[8, 9, 4, 2, 1],
   [8, 0, 2, 5, 12],
   [0, 4, 3, 5, 1],
   [2, 4, 6, 7, 5],
   [9, 6, 3, 2, 0],
   [12, 1, 2, 3, 7],
   [9, 11, 7, 3, 4],
   [11, 12, 5, 3, 6],
   [0, 1, 12, 13, 14, 9],
   [6, 4, 0, 8, 14, 10, 11],
   [9, 14, 11],
   [7, 6, 9, 10, 12],
   [8, 1, 5, 7, 11, 13],
   [14, 8, 12],
   [10, 9, 8, 13]]

/-- The pentagonal core `K` of `M` (Section 5.2), with marked 5-cycle
`v₁v₂v₃v₄v₅ = 15 14 18 17 16` in the labelling of `M`. -/
@[reducible] def K : MarkedGraph5 where
  V := Fin 15
  G := nbrGraph K.nbrs (by decide +kernel) (by decide +kernel)
  outer := ![11, 10, 14, 13, 12]
  outer_injective := fun i j =>
    (by decide +kernel : ∀ i j : Fin 5,
      (![11, 10, 14, 13, 12] : Fin 5 → Fin 15) i = ![11, 10, 14, 13, 12] j → i = j) i j
  outer_adj := by decide +kernel

/-- **Proposition 12, colouring part.**  `K` has no proper 4-colouring that is paired on its
boundary: the vertices `13` and `12` of `M` are both forced to the fourth colour, but they are
adjacent. -/
theorem K_pairedForbidding : K.PairedForbidding :=
  K.pairedForbidding_of_noExt [9, 8] (by decide +kernel)

/-- The identification of `opD K` with `M`. -/
def coreToM : Fin 15 ⊕ NewD → Fin 19
  | inl x => ⟨x.val + 4, by omega⟩
  | inr .u1 => 3
  | inr .u2 => 0
  | inr .u3 => 1
  | inr .u4 => 2

/-- The inverse of `coreToM`. -/
def mToCore (y : Fin 19) : Fin 15 ⊕ NewD :=
  if h : 4 ≤ y.val then inl ⟨y.val - 4, by omega⟩
  else if y.val = 0 then inr .u2
  else if y.val = 1 then inr .u3
  else if y.val = 2 then inr .u4
  else inr .u1

/-- **Proposition 13.**  `M` is the annulus glued onto its pentagonal core `K`. -/
theorem opD_K_iso_M : opD K ≃m M :=
  ⟨{ toFun := coreToM
     invFun := mToCore
     left_inv := (by decide +kernel : ∀ x, mToCore (coreToM x) = x)
     right_inv := (by decide +kernel : ∀ y, coreToM (mToCore y) = y)
     map_rel_iff' := fun {a b} =>
      (by decide +kernel : ∀ a b : Fin 15 ⊕ NewD,
        M.G.Adj (coreToM a) (coreToM b) ↔ (opD K).G.Adj a b) a b },
    false, 3, by decide +kernel⟩

end Conjecture30
