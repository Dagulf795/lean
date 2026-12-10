import Conjecture30.Operations

/-!
# Obstructions to being generated

* `not_generated_of_signature` : a marked graph whose outer vertices have degrees `5, 4, 4, 4`
  (in any cyclic position) is not generated.  This is the degree-signature obstruction
  (Lemmas 5 and 17 of the paper) in a form that does not depend on how Conjecture 30 is read.

The proof is by induction over `Generated`, carrying two auxiliary invariants (`ThickOrTrivial`,
`NoLowApex`).  The peeling argument is in `Peeling.lean`.
-/

open Finset Sum

namespace Conjecture30

/-! ### Small counting lemmas -/

theorem fin4_succ_ne : ∀ i : Fin 4, i + 1 ≠ i := by decide
theorem fin4_ne_succ : ∀ i : Fin 4, i ≠ i + 1 := by decide
theorem fin4_succ_ne_pred : ∀ i : Fin 4, i + 1 ≠ i - 1 := by decide
theorem fin4_ne_succ_succ : ∀ i : Fin 4, i ≠ i + 1 + 1 := by decide

theorem forall_fin4 {P : Fin 4 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ i; fin_cases i <;> assumption

section Count

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem card_filter_eq_one (a : V) : (univ.filter fun x => x = a).card = 1 := by
  have : (univ.filter fun x => x = a) = {a} := by ext; simp
  rw [this, card_singleton]

theorem card_filter_eq_two {a b : V} (h : a ≠ b) : (univ.filter fun x => x = a ∨ x = b).card = 2 := by
  have : (univ.filter fun x => x = a ∨ x = b) = {a, b} := by ext; simp
  rw [this, card_pair h]

theorem card_filter_eq_three {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (univ.filter fun x => x = a ∨ x = b ∨ x = c).card = 3 := by
  have : (univ.filter fun x => x = a ∨ x = b ∨ x = c) = {a, b, c} := by ext; simp
  rw [this, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]

theorem two_le_degree {G : SimpleGraph V} [DecidableRel G.Adj] {v a b : V} (ha : G.Adj v a)
    (hb : G.Adj v b) (hab : a ≠ b) : 2 ≤ G.degree v := by
  rw [degree_eq_card_filter, ← card_pair hab]
  apply card_le_card
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl <;> simpa

end Count

theorem card_filter_newC (p : NewC → Prop) [DecidablePred p] :
    (univ.filter p).card
      = (if p .u2 then 1 else 0) + (if p .u3 then 1 else 0) + (if p .u4 then 1 else 0) := by
  rw [card_filter]
  show ∑ n ∈ ({.u2, .u3, .u4} : Finset NewC), (if p n then 1 else 0) = _
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

namespace MarkedGraph

variable (C : MarkedGraph)

theorem two_le_outerDeg (i : Fin 4) : 2 ≤ C.outerDeg i := by
  have h1 := C.outer_adj i
  have h2 : C.G.Adj (C.outer i) (C.outer (i - 1)) := by
    have := C.outer_adj' (i - 1)
    rwa [sub_add_cancel] at this
  exact two_le_degree h1 h2 (C.outer_ne (fin4_succ_ne_pred i))

/-- Either the graph has no vertices off the marked cycle, or all four vertices of the marked
cycle have degree at least four. -/
def ThickOrTrivial : Prop :=
  (∀ x : C.V, x ∈ Set.range C.outer) ∨ ∀ i, 4 ≤ C.outerDeg i

/-- No vertex off the marked cycle that is adjacent to two consecutive vertices of the marked
cycle has degree exactly three. -/
def NoLowApex : Prop :=
  ∀ w, w ∉ Set.range C.outer → ∀ i, C.G.Adj w (C.outer i) → C.G.Adj w (C.outer (i + 1)) →
    C.G.degree w ≠ 3

/-- The marked cycle has one vertex of degree five and three vertices of degree four. -/
def HasSignature4445 : Prop :=
  ∃ i, C.outerDeg i = 5 ∧ ∀ j, j ≠ i → C.outerDeg j = 4

variable {C} {D : MarkedGraph}

/-! ### Transport along isomorphisms -/

theorem Iso.mem_range_outer {e : C.G ≃g D.G} {s : Bool} {k : Fin 4}
    (he : ∀ i, e (C.outer i) = D.outer (dih s k i)) (x : C.V) :
    e x ∈ Set.range D.outer ↔ x ∈ Set.range C.outer := by
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨i, rfl⟩ := dih_surjective s k j
    exact ⟨i, e.injective (by rw [he, hj])⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, (he i).symm⟩

theorem Iso.thickOrTrivial (h : C ≃m D) (hC : C.ThickOrTrivial) : D.ThickOrTrivial := by
  obtain ⟨e, s, k, he⟩ := h
  rcases hC with hC | hC
  · left
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact (Iso.mem_range_outer he x).2 (hC x)
  · right
    intro j
    obtain ⟨i, rfl⟩ := dih_surjective s k j
    have := hC i
    unfold outerDeg at this ⊢
    rwa [← he, e.degree_eq]

theorem Iso.noLowApex (h : C ≃m D) (hC : C.NoLowApex) : D.NoLowApex := by
  obtain ⟨e, s, k, he⟩ := h
  intro w hw j h1 h2
  obtain ⟨w, rfl⟩ := e.surjective w
  rw [Iso.mem_range_outer he] at hw
  rw [e.degree_eq]
  obtain ⟨i, ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩⟩ := dih_pair s k j
  · rw [← hi1, ← he, e.map_rel_iff] at h1
    rw [← hi2, ← he, e.map_rel_iff] at h2
    exact hC w hw i h1 h2
  · rw [← hi1, ← he, e.map_rel_iff] at h1
    rw [← hi2, ← he, e.map_rel_iff] at h2
    exact hC w hw i h2 h1

theorem Iso.hasSignature4445 (h : C ≃m D) (hD : D.HasSignature4445) : C.HasSignature4445 := by
  obtain ⟨σ, hσ, hdeg⟩ := h.exists_outerDeg
  obtain ⟨j, hj, hj'⟩ := hD
  obtain ⟨i, rfl⟩ := hσ.2 j
  refine ⟨i, by rw [← hdeg, hj], fun i' hi' => ?_⟩
  rw [← hdeg]
  exact hj' _ (fun h => hi' (hσ.1 h))

end MarkedGraph

open MarkedGraph

/-! ### The diamond -/

theorem diamond_thickOrTrivial : diamond.ThickOrTrivial := Or.inl fun x => ⟨x, rfl⟩

theorem diamond_noLowApex : diamond.NoLowApex := fun w hw => absurd ⟨w, rfl⟩ hw

theorem diamond_outerDeg_le (i : Fin 4) : diamond.outerDeg i ≤ 3 := by
  unfold outerDeg
  rw [degree_eq_card_filter]
  revert i
  decide

/-! ### Operation B -/

section OpB

variable (C : MarkedGraph)

@[simp] theorem opB_outer (i : Fin 4) : (opB C).outer i = inr i := rfl

theorem opB_inl_notMem_range (a : C.V) : (inl a : C.V ⊕ Fin 4) ∉ Set.range (opB C).outer := by
  rintro ⟨i, hi⟩
  simp at hi

theorem cycle4_degree (i : Fin 4) : cycle4.degree i = 2 := by
  rw [degree_eq_card_filter]
  revert i
  decide

theorem opB_outerDeg (i : Fin 4) : (opB C).outerDeg i = 4 := by
  show (glue C.G cycle4 (attB C)).degree (inr i) = 4
  rw [glue_degree_inr, cycle4_degree]
  have : (univ.filter fun a => attB C i a).card = 2 :=
    card_filter_eq_two (C.outer_ne (fin4_ne_succ i))
  omega

theorem card_attB_outer (j : Fin 4) : (univ.filter fun i => attB C i (C.outer j)).card = 2 := by
  simp only [attB, C.outer_injective.eq_iff]
  revert j
  decide

theorem opB_degree_inl_outer (j : Fin 4) :
    (opB C).G.degree (inl (C.outer j)) = C.outerDeg j + 2 := by
  show (glue C.G cycle4 (attB C)).degree (inl (C.outer j)) = _
  rw [glue_degree_inl, card_attB_outer]
  rfl

theorem opB_degree_inl_of_notMem {a : C.V} (ha : a ∉ Set.range C.outer) :
    (opB C).G.degree (inl a) = C.G.degree a := by
  show (glue C.G cycle4 (attB C)).degree (inl a) = _
  rw [glue_degree_inl]
  have : (univ.filter fun i => attB C i a) = ∅ := by
    ext i
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    rintro (h | h) <;> exact ha ⟨_, h.symm⟩
  rw [this, card_empty, add_zero]

/-- A vertex adjacent to `uᵢ` and `uᵢ₊₁` in `opB C` and not on the new marked cycle is `vᵢ₊₁`. -/
theorem attB_inter {i : Fin 4} {a : C.V} (h1 : attB C i a) (h2 : attB C (i + 1) a) :
    a = C.outer (i + 1) := by
  rcases h1 with rfl | rfl
  · rcases h2 with h | h
    · exact h
    · exact absurd (C.outer_injective h) (fin4_ne_succ_succ i)
  · rfl

theorem opB_thickOrTrivial : (opB C).ThickOrTrivial :=
  Or.inr fun i => by rw [opB_outerDeg]

theorem opB_noLowApex : (opB C).NoLowApex := by
  rintro (a | j) hw i h1 h2
  · have ha : a = C.outer (i + 1) := attB_inter C h1 h2
    subst ha
    rw [opB_degree_inl_outer]
    have := C.two_le_outerDeg (i + 1)
    omega
  · exact absurd ⟨j, rfl⟩ hw

theorem opB_not_hasSignature : ¬ (opB C).HasSignature4445 := by
  rintro ⟨i, hi, -⟩
  rw [opB_outerDeg] at hi
  omega

end OpB

/-! ### Operation A -/

section OpA

variable (C : MarkedGraph)

@[simp] theorem opA_outer (i : Fin 4) : (opA C).outer i = inr (.u i) := rfl

theorem ringA_degree_u (i : Fin 4) : ringA.degree (.u i) = 5 := by
  rw [degree_eq_card_filter]
  revert i
  decide

theorem ringA_degree_y (i : Fin 4) : ringA.degree (.y i) = 4 := by
  rw [degree_eq_card_filter]
  revert i
  decide

theorem opA_outerDeg (i : Fin 4) : (opA C).outerDeg i = 5 := by
  show (glue C.G ringA (attA C)).degree (inr (.u i)) = 5
  rw [glue_degree_inr, ringA_degree_u]
  have : (univ.filter fun a => attA C (.u i) a) = ∅ := by
    ext a
    simp [attA]
  rw [this, card_empty]

theorem opA_degree_y (i : Fin 4) : (opA C).G.degree (inr (.y i)) = 5 := by
  show (glue C.G ringA (attA C)).degree (inr (.y i)) = 5
  rw [glue_degree_inr, ringA_degree_y]
  have : (univ.filter fun a => attA C (.y i) a).card = 1 := card_filter_eq_one _
  omega

/-- A new vertex adjacent to `uᵢ` and `uᵢ₊₁` and different from all `uⱼ` is `yᵢ`. -/
theorem ringAdj_apex : ∀ (n : NewA) (i : Fin 4), ringAdj n (.u i) = true →
    ringAdj n (.u (i + 1)) = true → (∀ j, n ≠ .u j) → n = .y i := by
  decide

theorem opA_thickOrTrivial : (opA C).ThickOrTrivial :=
  Or.inr fun i => by rw [opA_outerDeg]; omega

theorem opA_noLowApex : (opA C).NoLowApex := by
  rintro (a | n) hw i h1 h2
  · exact absurd h1 (by simp [opA, attA])
  · have hn : n = .y i := ringAdj_apex n i h1 h2 (fun j hj => hw ⟨j, by rw [hj]⟩)
    subst hn
    rw [opA_degree_y]
    omega

theorem opA_not_hasSignature : ¬ (opA C).HasSignature4445 := by
  rintro ⟨i, -, hi⟩
  have := hi (i + 1) (fin4_succ_ne i)
  rw [opA_outerDeg] at this
  omega

end OpA

/-! ### Operation C -/

section OpC

variable (C : MarkedGraph) (u : C.V)

@[simp] theorem opC_outer_zero : (opC C u).outer 0 = inl u := rfl
@[simp] theorem opC_outer_one : (opC C u).outer 1 = inr .u2 := rfl
@[simp] theorem opC_outer_two : (opC C u).outer 2 = inr .u3 := rfl
@[simp] theorem opC_outer_three : (opC C u).outer 3 = inr .u4 := rfl

theorem opC_inr_mem_range (n : NewC) : (inr n : C.V ⊕ NewC) ∈ Set.range (opC C u).outer := by
  cases n
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

theorem opC_inl_mem_range {a : C.V} (h : (inl a : C.V ⊕ NewC) ∈ Set.range (opC C u).outer) :
    a = u := by
  obtain ⟨i, hi⟩ := h
  fin_cases i
  · exact (inl_injective hi).symm
  · exact absurd hi (by simp [outerC])
  · exact absurd hi (by simp [outerC])
  · exact absurd hi (by simp [outerC])

theorem path3_degree_u2 : path3.degree .u2 = 1 := by rw [degree_eq_card_filter]; decide
theorem path3_degree_u3 : path3.degree .u3 = 2 := by rw [degree_eq_card_filter]; decide
theorem path3_degree_u4 : path3.degree .u4 = 1 := by rw [degree_eq_card_filter]; decide

variable {C u}

theorem ne_outer_of_notMem (hu : u ∉ Set.range C.outer) (j : Fin 4) : u ≠ C.outer j :=
  fun h => hu ⟨j, h.symm⟩

variable (hu : u ∉ Set.range C.outer)
include hu

theorem opC_outerDeg_zero : (opC C u).outerDeg 0 = C.G.degree u + 2 := by
  show (glue (delEdge C.G (C.outer 0) (C.outer 1)) path3 (attC C u)).degree (inl u) = _
  rw [glue_degree_inl, delEdge_degree_of_ne _ _ _ (ne_outer_of_notMem hu 0) (ne_outer_of_notMem hu 1),
    card_filter_newC]
  simp [attC, ne_outer_of_notMem hu]

theorem opC_outerDeg_one : (opC C u).outerDeg 1 = 4 := by
  show (glue (delEdge C.G (C.outer 0) (C.outer 1)) path3 (attC C u)).degree (inr .u2) = _
  rw [glue_degree_inr, path3_degree_u2]
  have : (univ.filter fun a => attC C u .u2 a).card = 3 :=
    card_filter_eq_three (ne_outer_of_notMem hu 1) (ne_outer_of_notMem hu 2)
      (C.outer_ne (by decide))
  omega

omit hu in
theorem opC_outerDeg_two : (opC C u).outerDeg 2 = 4 := by
  show (glue (delEdge C.G (C.outer 0) (C.outer 1)) path3 (attC C u)).degree (inr .u3) = _
  rw [glue_degree_inr, path3_degree_u3]
  have : (univ.filter fun a => attC C u .u3 a).card = 2 :=
    card_filter_eq_two (C.outer_ne (by decide))
  omega

theorem opC_outerDeg_three : (opC C u).outerDeg 3 = 4 := by
  show (glue (delEdge C.G (C.outer 0) (C.outer 1)) path3 (attC C u)).degree (inr .u4) = _
  rw [glue_degree_inr, path3_degree_u4]
  have : (univ.filter fun a => attC C u .u4 a).card = 3 :=
    card_filter_eq_three (C.outer_ne (by decide)) (ne_outer_of_notMem hu 3).symm
      (ne_outer_of_notMem hu 0).symm
  omega

omit hu in
theorem outer_adj_zero_one (C : MarkedGraph) : C.G.Adj (C.outer 0) (C.outer 1) := C.outer_adj 0

/-- Degrees in `opC C u` of the old outer vertices `v₁, v₂` (unchanged) and `v₃, v₄` (`+ 2`). -/
theorem opC_degree_inl_outer_zero :
    (opC C u).G.degree (inl (C.outer 0)) = C.outerDeg 0 := by
  show (glue (delEdge C.G (C.outer 0) (C.outer 1)) path3 (attC C u)).degree (inl (C.outer 0)) = _
  have h := delEdge_degree_left C.G _ _ (outer_adj_zero_one C)
  rw [glue_degree_inl, card_filter_newC]
  simp only [attC, C.outer_injective.eq_iff, (ne_outer_of_notMem hu 0).symm]
  unfold outerDeg
  simp
  omega

theorem opC_degree_inl_outer_one :
    (opC C u).G.degree (inl (C.outer 1)) = C.outerDeg 1 := by
  show (glue (delEdge C.G (C.outer 0) (C.outer 1)) path3 (attC C u)).degree (inl (C.outer 1)) = _
  have h := delEdge_degree_right C.G _ _ (outer_adj_zero_one C)
  rw [glue_degree_inl, card_filter_newC]
  simp only [attC, C.outer_injective.eq_iff, (ne_outer_of_notMem hu 1).symm]
  unfold outerDeg
  simp
  omega

theorem opC_degree_inl_outer_two :
    (opC C u).G.degree (inl (C.outer 2)) = C.outerDeg 2 + 2 := by
  show (glue (delEdge C.G (C.outer 0) (C.outer 1)) path3 (attC C u)).degree (inl (C.outer 2)) = _
  rw [glue_degree_inl, delEdge_degree_of_ne _ _ _ (C.outer_ne (by decide)) (C.outer_ne (by decide)),
    card_filter_newC]
  simp only [attC, C.outer_injective.eq_iff, (ne_outer_of_notMem hu 2).symm]
  unfold outerDeg
  simp

theorem opC_degree_inl_outer_three :
    (opC C u).G.degree (inl (C.outer 3)) = C.outerDeg 3 + 2 := by
  show (glue (delEdge C.G (C.outer 0) (C.outer 1)) path3 (attC C u)).degree (inl (C.outer 3)) = _
  rw [glue_degree_inl, delEdge_degree_of_ne _ _ _ (C.outer_ne (by decide)) (C.outer_ne (by decide)),
    card_filter_newC]
  simp only [attC, C.outer_injective.eq_iff, (ne_outer_of_notMem hu 3).symm]
  unfold outerDeg
  simp

variable (h0 : C.G.Adj u (C.outer 0)) (h1 : C.G.Adj u (C.outer 1))
include h0 h1

theorem opC_thickOrTrivial : (opC C u).ThickOrTrivial := by
  right
  have h2 : 2 ≤ C.G.degree u := two_le_degree h0 h1 (C.outer_ne (by decide))
  rw [forall_fin4, opC_outerDeg_zero hu, opC_outerDeg_one hu, opC_outerDeg_two,
    opC_outerDeg_three hu]
  omega

omit h0 h1 in
theorem opC_noLowApex (hC : C.ThickOrTrivial) : (opC C u).NoLowApex := by
  have hthick : ∀ i, 4 ≤ C.outerDeg i := by
    rcases hC with hC | hC
    · exact absurd (hC u) hu
    · exact hC
  have d0 := opC_degree_inl_outer_zero hu
  have d1 := opC_degree_inl_outer_one hu
  have d2 := opC_degree_inl_outer_two hu
  have d3 := opC_degree_inl_outer_three hu
  have t0 := hthick 0
  have t1 := hthick 1
  have t2 := hthick 2
  have t3 := hthick 3
  rintro (a | n) hw i ha1 ha2
  · have hau : a ≠ u := fun h => hw (h ▸ ⟨0, rfl⟩)
    -- `a` is one of the old outer vertices in every case
    have key : a = C.outer 0 ∨ a = C.outer 1 ∨ a = C.outer 2 ∨ a = C.outer 3 := by
      fin_cases i
      · have : attC C u .u2 a := ha2
        rcases this with h | h | h
        · exact absurd h hau
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · have : attC C u .u2 a := ha1
        rcases this with h | h | h
        · exact absurd h hau
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · have : attC C u .u3 a := ha1
        rcases this with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · have : attC C u .u4 a := ha1
        rcases this with h | h | h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inl h
        · exact absurd h hau
    rcases key with rfl | rfl | rfl | rfl <;> omega
  · exact absurd (opC_inr_mem_range C u n) hw

omit h0 h1 in
theorem opC_not_hasSignature (h0 : C.G.Adj u (C.outer 0)) (h1 : C.G.Adj u (C.outer 1))
    (hC : C.NoLowApex) : ¬ (opC C u).HasSignature4445 := by
  rintro ⟨i, hi, -⟩
  have e0 := opC_outerDeg_zero hu
  have e1 := opC_outerDeg_one hu
  have e2 := opC_outerDeg_two (C := C) (u := u)
  have e3 := opC_outerDeg_three hu
  have h3 : C.G.degree u = 3 := by
    fin_cases i <;> simp at hi <;> omega
  exact hC u hu 0 h0 h1 h3

end OpC

/-! ### The signature obstruction -/

/-- Invariants of the generated class. -/
theorem Generated.invariants {D : MarkedGraph} (h : Generated D) :
    D.ThickOrTrivial ∧ D.NoLowApex ∧ ¬ D.HasSignature4445 := by
  induction h with
  | diamond =>
    refine ⟨diamond_thickOrTrivial, diamond_noLowApex, ?_⟩
    rintro ⟨i, hi, -⟩
    have := diamond_outerDeg_le i
    omega
  | iso _ hiso ih =>
    exact ⟨hiso.thickOrTrivial ih.1, hiso.noLowApex ih.2.1, fun h => ih.2.2 (hiso.hasSignature4445 h)⟩
  | opA _ _ => exact ⟨opA_thickOrTrivial _, opA_noLowApex _, opA_not_hasSignature _⟩
  | opB _ _ => exact ⟨opB_thickOrTrivial _, opB_noLowApex _, opB_not_hasSignature _⟩
  | opC u _ h0 h1 hu ih =>
    exact ⟨opC_thickOrTrivial hu h0 h1, opC_noLowApex hu ih.1, opC_not_hasSignature hu h0 h1 ih.2.1⟩

/-- **Degree-signature obstruction.**  A marked graph whose marked cycle has one vertex of degree
five and three vertices of degree four cannot be obtained from the diamond by Operations A, B, C
— even if the operations are applied to arbitrary graphs. -/
theorem not_generated_of_signature {D : MarkedGraph} (h : D.HasSignature4445) : ¬ Generated D :=
  fun hD => hD.invariants.2.2 h

end Conjecture30
