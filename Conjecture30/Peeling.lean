import Conjecture30.Obstruction

/-!
# The peeling argument

Operation B can be undone: deleting the marked cycle of `opB X` recovers `X`.  Consequently, if
`X` is not generated then `opB X` is not generated either (Proposition 16 of the paper).
-/

open Finset Sum

namespace Conjecture30

open MarkedGraph

/-- In `opB X` the only vertex off the marked cycle adjacent to both `uᵢ` and `uᵢ₋₁` is `vᵢ`.
This is the index bookkeeping for transporting that fact along a dihedral relabelling. -/
theorem dih_peel : ∀ (s : Bool) (k i j : Fin 4), (j = dih s k i ∨ j = dih s k i + 1) →
    (j = dih s k (i - 1) ∨ j = dih s k (i - 1) + 1) → j = dih s (if s then k + 1 else k) i := by
  decide

/-- **Peeling.**  An isomorphism `opB C ≃m opB X` restricts to an isomorphism `C ≃m X`. -/
theorem opB_iso_opB {C X : MarkedGraph} (h : opB C ≃m opB X) : C ≃m X := by
  obtain ⟨e, s, k, he⟩ := h
  have he' : ∀ i, e (inr i) = inr (dih s k i) := he
  have hinl : ∀ a : C.V, ∃ b : X.V, e (inl a) = inl b := by
    intro a
    rcases hx : e (inl a) with b | j
    · exact ⟨b, rfl⟩
    · obtain ⟨i, rfl⟩ := dih_surjective s k j
      rw [← he'] at hx
      exact absurd (e.injective hx) (by simp)
  have hinl' : ∀ b : X.V, ∃ a : C.V, e.symm (inl b) = inl a := by
    intro b
    rcases hx : e.symm (inl b) with a | i
    · exact ⟨a, rfl⟩
    · have : e (inr i) = inl b := by rw [← hx]; simp
      rw [he'] at this
      exact absurd this (by simp)
  choose f hf using hinl
  choose g hg using hinl'
  have hgf : ∀ a, g (f a) = a := fun a => by
    have := hg (f a)
    rw [← hf, e.symm_apply_apply] at this
    exact (inl_injective this).symm
  have hfg : ∀ b, f (g b) = b := fun b => by
    have := hf (g b)
    rw [← hg, e.apply_symm_apply] at this
    exact (inl_injective this).symm
  let φ : C.G ≃g X.G :=
    { toFun := f, invFun := g, left_inv := hgf, right_inv := hfg,
      map_rel_iff' := by
        intro a b
        show X.G.Adj (f a) (f b) ↔ C.G.Adj a b
        have := e.map_rel_iff (a := inl a) (b := inl b)
        rw [hf, hf] at this
        exact this }
  refine ⟨φ, s, (if s then k + 1 else k), fun i => ?_⟩
  show f (C.outer i) = _
  have a1 : (opB C).G.Adj (inl (C.outer i)) (inr i) := Or.inl rfl
  have a2 : (opB C).G.Adj (inl (C.outer i)) (inr (i - 1)) := Or.inr (by rw [sub_add_cancel])
  rw [← e.map_rel_iff, hf, he'] at a1 a2
  have a1' : attB X (dih s k i) (f (C.outer i)) := a1
  have a2' : attB X (dih s k (i - 1)) (f (C.outer i)) := a2
  obtain ⟨j, hj, hj1⟩ : ∃ j, f (C.outer i) = X.outer j ∧ (j = dih s k i ∨ j = dih s k i + 1) := by
    rcases a1' with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  have hj2 : j = dih s k (i - 1) ∨ j = dih s k (i - 1) + 1 := by
    rw [hj] at a2'
    rcases a2' with h | h
    · exact Or.inl (X.outer_injective h)
    · exact Or.inr (X.outer_injective h)
  rw [hj, dih_peel s k i j hj1 hj2]

/-- Index bookkeeping for `not_opC_iso_opB`. -/
theorem dih_opC_opB : ∀ (s : Bool) (k j₁ j₂ : Fin 4),
    (j₁ = dih s k 0 ∨ j₁ = dih s k 0 + 1) → (j₁ = dih s k 3 ∨ j₁ = dih s k 3 + 1) →
    (j₂ = dih s k 0 ∨ j₂ = dih s k 0 + 1) → (j₂ = dih s k 1 ∨ j₂ = dih s k 1 + 1) →
    j₂ = j₁ + 1 ∨ j₁ = j₂ + 1 := by
  decide

/-- The output of Operation C is never isomorphic to an output of Operation B: in `opC C u` the
two vertices `v₁, v₂` next to `u₁` behind the marked cycle are non-adjacent (the edge `v₁v₂` has
been deleted), whereas in `opB X` the corresponding vertices are consecutive on the old marked
cycle. -/
theorem not_opC_iso_opB {C X : MarkedGraph} {u : C.V} (h0 : C.G.Adj u (C.outer 0))
    (h1 : C.G.Adj u (C.outer 1)) : ¬ (opC C u ≃m opB X) := by
  rintro ⟨e, s, k, he⟩
  have he0 : e (inl u) = inr (dih s k 0) := he 0
  have he1 : e (inr .u2) = inr (dih s k 1) := he 1
  have he3 : e (inr .u4) = inr (dih s k 3) := he 3
  have hne0 : C.outer 0 ≠ u := (C.G.ne_of_adj h0).symm
  have hne1 : C.outer 1 ≠ u := (C.G.ne_of_adj h1).symm
  have key : ∀ a : C.V, a ≠ u → ∃ b : X.V, e (inl a) = inl b := by
    intro a ha
    rcases hx : e (inl a) with b | j
    · exact ⟨b, rfl⟩
    · obtain ⟨i, rfl⟩ := dih_surjective s k j
      have hx' : e (inl a) = e ((opC C u).outer i) := by rw [hx, he]
      exact absurd (opC_inl_mem_range C u ⟨i, (e.injective hx').symm⟩) ha
  obtain ⟨b0, hb0⟩ := key _ hne0
  obtain ⟨b1, hb1⟩ := key _ hne1
  have A0u : (opC C u).G.Adj (inl (C.outer 0)) (inl u) := ⟨h0.symm, by
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact hne1 h.symm
    · exact C.outer_ne (by decide) h⟩
  have A1u : (opC C u).G.Adj (inl (C.outer 1)) (inl u) := ⟨h1.symm, by
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact C.outer_ne (by decide) h
    · exact hne0 h.symm⟩
  have A04 : (opC C u).G.Adj (inl (C.outer 0)) (inr .u4) := Or.inr (Or.inl rfl)
  have A12 : (opC C u).G.Adj (inl (C.outer 1)) (inr .u2) := Or.inr (Or.inl rfl)
  have N01 : ¬ (opC C u).G.Adj (inl (C.outer 0)) (inl (C.outer 1)) :=
    fun h => h.2 (Or.inl ⟨rfl, rfl⟩)
  rw [← e.map_rel_iff, hb0, he0] at A0u
  rw [← e.map_rel_iff, hb1, he0] at A1u
  rw [← e.map_rel_iff, hb0, he3] at A04
  rw [← e.map_rel_iff, hb1, he1] at A12
  rw [← e.map_rel_iff, hb0, hb1] at N01
  have B0u : attB X (dih s k 0) b0 := A0u
  have B1u : attB X (dih s k 0) b1 := A1u
  have B04 : attB X (dih s k 3) b0 := A04
  have B12 : attB X (dih s k 1) b1 := A12
  have idx : ∀ {b : X.V} {m n : Fin 4}, attB X m b → attB X n b →
      ∃ j, b = X.outer j ∧ (j = m ∨ j = m + 1) ∧ (j = n ∨ j = n + 1) := by
    intro b m n hm hn
    obtain ⟨j, hj, hjm⟩ : ∃ j, b = X.outer j ∧ (j = m ∨ j = m + 1) := by
      rcases hm with h | h
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
    refine ⟨j, hj, hjm, ?_⟩
    rw [hj] at hn
    rcases hn with h | h
    · exact Or.inl (X.outer_injective h)
    · exact Or.inr (X.outer_injective h)
  obtain ⟨j₁, rfl, p1, p2⟩ := idx B0u B04
  obtain ⟨j₂, rfl, q1, q2⟩ := idx B1u B12
  apply N01
  show X.G.Adj (X.outer j₁) (X.outer j₂)
  rcases dih_opC_opB s k j₁ j₂ p1 p2 q1 q2 with h | h
  · rw [h]; exact X.outer_adj j₁
  · rw [h]; exact X.outer_adj' j₂

/-- **Proposition 16 (peeling).**  If `X` cannot be obtained from the diamond, neither can
`opB X`. -/
theorem opB_not_generated {X : MarkedGraph} (hX : ¬ Generated X) : ¬ Generated (opB X) := by
  suffices h : ∀ D, Generated D → ¬ D ≃m opB X from fun hg => h _ hg (Iso.refl _)
  intro D hD
  induction hD with
  | diamond =>
    intro h
    have h1 := h.card_eq
    have h2 : 0 < Fintype.card X.V := Fintype.card_pos_iff.mpr ⟨X.outer 0⟩
    simp at h1
    omega
  | iso _ hiso ih => exact fun h => ih (hiso.trans h)
  | opA _ _ =>
    intro h
    obtain ⟨σ, -, hσ⟩ := h.exists_outerDeg
    have := hσ 0
    rw [opB_outerDeg, opA_outerDeg] at this
    omega
  | opB hC _ => exact fun h => hX (Generated.iso hC (opB_iso_opB h))
  | opC u _ h0 h1 _ _ => exact not_opC_iso_opB h0 h1

end Conjecture30
