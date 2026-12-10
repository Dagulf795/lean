import Conjecture30.Annulus

/-!
# The strict reading and the order obstruction

`StrictGenerated` is the generated class when Operations B and C are only applied with the side
conditions under which the output can be a 4-candidate: the outer cycle must be induced, and for
Operation C the two end vertices `v₁, v₂` of the deleted edge must have degree at least five
(they become internal vertices of the output with unchanged degree).  The family `𝒢` of the
paper, in which every graph of a generating sequence is a 4-candidate, is contained in this class.

* `StrictGenerated.card_eq` : **Lemma 6 (order obstruction)**.  The number of vertices of a
  strictly generated graph is `4`, or `4 + 12a + 4b + 3c` with `a ≥ 1` and `c ≤ a` (Operation C
  can only be applied immediately after Operation A).
* `StrictGenerated.card_ne` : in particular there is no such graph on `17, 18, 21, 22, 25` or `26`
  vertices.
* `M_bichromaticForbidding'` : the second proof of Proposition 8, through the annulus transfer.
-/

open Finset Sum

namespace Conjecture30

open MarkedGraph

/-! ### More transport along isomorphisms -/

/-- A dihedral relabelling maps each diagonal pair of indices to a diagonal pair. -/
theorem dih_diag : ∀ (s : Bool) (k : Fin 4),
    (((dih s k 0 = 0 ∧ dih s k 2 = 2) ∨ (dih s k 0 = 2 ∧ dih s k 2 = 0)) ∧
      ((dih s k 1 = 1 ∧ dih s k 3 = 3) ∨ (dih s k 1 = 3 ∧ dih s k 3 = 1))) ∨
    (((dih s k 0 = 1 ∧ dih s k 2 = 3) ∨ (dih s k 0 = 3 ∧ dih s k 2 = 1)) ∧
      ((dih s k 1 = 0 ∧ dih s k 3 = 2) ∨ (dih s k 1 = 2 ∧ dih s k 3 = 0))) := by
  decide

namespace MarkedGraph

variable {C D : MarkedGraph}

theorem Iso.exists_dih (h : C ≃m D) :
    ∃ (s : Bool) (k : Fin 4), ∀ i, D.outerDeg (dih s k i) = C.outerDeg i := by
  obtain ⟨e, s, k, he⟩ := h
  refine ⟨s, k, fun i => ?_⟩
  unfold outerDeg
  rw [← he, e.degree_eq]

/-- Being bichromatic-forbidding is invariant under isomorphism of marked graphs. -/
theorem Iso.bichromaticForbidding (h : C ≃m D) (hC : C.BichromaticForbidding) :
    D.BichromaticForbidding := by
  obtain ⟨e, s, k, he⟩ := h
  rintro c ⟨h02, h13⟩
  let c' : C.G.Coloring (Fin 4) :=
    SimpleGraph.Coloring.mk (fun x => c (e x)) (fun {a b} hab => c.valid (e.map_rel_iff.mpr hab))
  apply hC c'
  show c (e (C.outer 0)) = c (e (C.outer 2)) ∧ c (e (C.outer 1)) = c (e (C.outer 3))
  rw [he, he, he, he]
  rcases dih_diag s k with ⟨(⟨a, b⟩ | ⟨a, b⟩), (⟨p, q⟩ | ⟨p, q⟩)⟩ | ⟨(⟨a, b⟩ | ⟨a, b⟩), (⟨p, q⟩ | ⟨p, q⟩)⟩ <;>
    rw [a, b, p, q] <;> first
      | exact ⟨h02, h13⟩ | exact ⟨h02, h13.symm⟩ | exact ⟨h02.symm, h13⟩
      | exact ⟨h02.symm, h13.symm⟩ | exact ⟨h13, h02⟩ | exact ⟨h13, h02.symm⟩
      | exact ⟨h13.symm, h02⟩ | exact ⟨h13.symm, h02.symm⟩

/-- Having an induced marked cycle is invariant under isomorphism of marked graphs. -/
theorem Iso.outerInduced (h : C ≃m D) (hD : D.OuterInduced) : C.OuterInduced := by
  obtain ⟨e, s, k, he⟩ := h
  obtain ⟨h1, h2⟩ := hD
  have t1 : C.G.Adj (C.outer 0) (C.outer 2) ↔ D.G.Adj (D.outer (dih s k 0)) (D.outer (dih s k 2)) := by
    rw [← he, ← he, e.map_rel_iff]
  have t2 : C.G.Adj (C.outer 1) (C.outer 3) ↔ D.G.Adj (D.outer (dih s k 1)) (D.outer (dih s k 3)) := by
    rw [← he, ← he, e.map_rel_iff]
  rw [OuterInduced, t1, t2]
  rcases dih_diag s k with ⟨(⟨a, b⟩ | ⟨a, b⟩), (⟨p, q⟩ | ⟨p, q⟩)⟩ | ⟨(⟨a, b⟩ | ⟨a, b⟩), (⟨p, q⟩ | ⟨p, q⟩)⟩ <;>
    rw [a, b, p, q] <;> first
      | exact ⟨h1, h2⟩ | exact ⟨h1, fun h => h2 h.symm⟩ | exact ⟨fun h => h1 h.symm, h2⟩
      | exact ⟨fun h => h1 h.symm, fun h => h2 h.symm⟩ | exact ⟨h2, h1⟩
      | exact ⟨h2, fun h => h1 h.symm⟩ | exact ⟨fun h => h2 h.symm, h1⟩
      | exact ⟨fun h => h2 h.symm, fun h => h1 h.symm⟩

/-- With an induced marked cycle, a common neighbour of `outer 0` and `outer 1` is off the
cycle. -/
theorem OuterInduced.notMem_range (h : C.OuterInduced) {u : C.V} (h0 : C.G.Adj u (C.outer 0))
    (h1 : C.G.Adj u (C.outer 1)) : u ∉ Set.range C.outer := by
  rintro ⟨j, rfl⟩
  fin_cases j
  · exact C.G.irrefl h0
  · exact C.G.irrefl h1
  · exact h.1 h0.symm
  · exact h.2 h1.symm

end MarkedGraph

/-- **Second proof of Proposition 8**: `M` is the annulus glued onto the paired-forbidding core
`K`, so it is bichromatic-forbidding by the annulus transfer (Lemma 11). -/
theorem M_bichromaticForbidding' : M.BichromaticForbidding :=
  opD_K_iso_M.bichromaticForbidding ((opD_bichromaticForbidding_iff K).2 K_pairedForbidding)

/-! ### The strict class -/

/-- The class of marked graphs obtained from the diamond when Operation B is only applied to
graphs with induced outer cycle, and Operation C only when moreover `v₁` and `v₂` have degree at
least five.  These conditions are necessary for the outputs to be 4-candidates, so this class
contains the family `𝒢` of the paper. -/
inductive StrictGenerated : MarkedGraph → Prop
  | diamond : StrictGenerated diamond
  | iso {C D : MarkedGraph} : StrictGenerated C → C ≃m D → StrictGenerated D
  | opA {C : MarkedGraph} : StrictGenerated C → StrictGenerated (opA C)
  | opB {C : MarkedGraph} : StrictGenerated C → C.OuterInduced → StrictGenerated (opB C)
  | opC {C : MarkedGraph} (u : C.V) : StrictGenerated C → C.OuterInduced →
      C.G.Adj u (C.outer 0) → C.G.Adj u (C.outer 1) → 5 ≤ C.outerDeg 0 → 5 ≤ C.outerDeg 1 →
      StrictGenerated (opC C u)

/-- The strict class is contained in the generated class. -/
theorem StrictGenerated.generated {D : MarkedGraph} (h : StrictGenerated D) : Generated D := by
  induction h with
  | diamond => exact Generated.diamond
  | iso _ hiso ih => exact Generated.iso ih hiso
  | opA _ ih => exact Generated.opA ih
  | opB _ _ ih => exact Generated.opB ih
  | opC u _ hind h0 h1 _ _ ih => exact Generated.opC u ih h0 h1 (hind.notMem_range h0 h1)

theorem diamond_not_outerInduced : ¬ diamond.OuterInduced := by decide

theorem card_newA : Fintype.card NewA = 12 := by decide

theorem card_newC : Fintype.card NewC = 3 := by decide

/-- The state of a strictly generated graph: it is diamond-like (4 vertices, outer cycle not
induced), or it was produced last by Operation A (all outer degrees five, and one application of
Operation A not yet followed by Operation C), or last by Operation B or C (every edge of the outer
cycle has an end of degree four). -/
theorem StrictGenerated.state {D : MarkedGraph} (h : StrictGenerated D) :
    (Fintype.card D.V = 4 ∧ ¬ D.OuterInduced) ∨
    (∃ a b c : ℕ, c + 1 ≤ a ∧ Fintype.card D.V = 4 + 12 * a + 4 * b + 3 * c ∧
      ∀ i, D.outerDeg i = 5) ∨
    (∃ a b c : ℕ, 1 ≤ a ∧ c ≤ a ∧ Fintype.card D.V = 4 + 12 * a + 4 * b + 3 * c ∧
      ∀ i, D.outerDeg i = 4 ∨ D.outerDeg (i + 1) = 4) := by
  induction h with
  | diamond => exact Or.inl ⟨Fintype.card_fin 4, diamond_not_outerInduced⟩
  | @iso C D _ hiso ih =>
    have hcard := hiso.card_eq
    obtain ⟨s, k, hdeg⟩ := hiso.exists_dih
    rcases ih with ⟨h4, hni⟩ | ⟨a, b, c, hc, hcd, hd⟩ | ⟨a, b, c, ha, hc, hcd, hd⟩
    · exact Or.inl ⟨by omega, fun hD => hni (hiso.outerInduced hD)⟩
    · refine Or.inr (Or.inl ⟨a, b, c, hc, by omega, fun j => ?_⟩)
      obtain ⟨i, rfl⟩ := dih_surjective s k j
      rw [hdeg, hd]
    · refine Or.inr (Or.inr ⟨a, b, c, ha, hc, by omega, fun j => ?_⟩)
      obtain ⟨i, ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩⟩ := dih_pair s k j
      · rw [← hi2, ← hi1, hdeg, hdeg]
        exact hd i
      · rw [← hi2, ← hi1, hdeg, hdeg]
        exact (hd i).symm
  | @opA C _ ih =>
    have hcard : Fintype.card (Conjecture30.opA C).V = Fintype.card C.V + 12 := by
      show Fintype.card (C.V ⊕ NewA) = _
      rw [Fintype.card_sum, card_newA]
    refine Or.inr (Or.inl ?_)
    rcases ih with ⟨h4, -⟩ | ⟨a, b, c, hc, hcd, -⟩ | ⟨a, b, c, ha, hc, hcd, -⟩
    · exact ⟨1, 0, 0, by omega, by omega, opA_outerDeg C⟩
    · exact ⟨a + 1, b, c, by omega, by omega, opA_outerDeg C⟩
    · exact ⟨a + 1, b, c, by omega, by omega, opA_outerDeg C⟩
  | @opB C _ hind ih =>
    have hcard : Fintype.card (Conjecture30.opB C).V = Fintype.card C.V + 4 := by
      show Fintype.card (C.V ⊕ Fin 4) = _
      rw [Fintype.card_sum, Fintype.card_fin]
    refine Or.inr (Or.inr ?_)
    rcases ih with ⟨-, hni⟩ | ⟨a, b, c, hc, hcd, -⟩ | ⟨a, b, c, ha, hc, hcd, -⟩
    · exact absurd hind hni
    · exact ⟨a, b + 1, c, by omega, by omega, by omega, fun i => Or.inl (opB_outerDeg C i)⟩
    · exact ⟨a, b + 1, c, ha, hc, by omega, fun i => Or.inl (opB_outerDeg C i)⟩
  | @opC C u _ hind h0 h1 hd0 hd1 ih =>
    have hu := hind.notMem_range h0 h1
    have hcard : Fintype.card (Conjecture30.opC C u).V = Fintype.card C.V + 3 := by
      show Fintype.card (C.V ⊕ NewC) = _
      rw [Fintype.card_sum, card_newC]
    refine Or.inr (Or.inr ?_)
    rcases ih with ⟨-, hni⟩ | ⟨a, b, c, hc, hcd, -⟩ | ⟨a, b, c, ha, hc, hcd, hd⟩
    · exact absurd hind hni
    · refine ⟨a, b, c + 1, by omega, by omega, by omega, ?_⟩
      rw [forall_fin4]
      exact ⟨Or.inr (opC_outerDeg_one hu), Or.inl (opC_outerDeg_one hu),
        Or.inl opC_outerDeg_two, Or.inl (opC_outerDeg_three hu)⟩
    · have := hd 0
      have h01 : C.outerDeg (0 + 1) = C.outerDeg 1 := rfl
      omega

/-- **Lemma 6 (order obstruction).**  A strictly generated graph has `4` vertices, or
`4 + 12a + 4b + 3c` vertices with `a ≥ 1` and `c ≤ a`, where `a, b, c` count the applications of
Operations A, B, C. -/
theorem StrictGenerated.card_eq {D : MarkedGraph} (h : StrictGenerated D) :
    Fintype.card D.V = 4 ∨
      ∃ a b c : ℕ, 1 ≤ a ∧ c ≤ a ∧ Fintype.card D.V = 4 + 12 * a + 4 * b + 3 * c := by
  rcases h.state with ⟨h4, -⟩ | ⟨a, b, c, hc, hcd, -⟩ | ⟨a, b, c, ha, hc, hcd, -⟩
  · exact Or.inl h4
  · exact Or.inr ⟨a, b, c, by omega, by omega, hcd⟩
  · exact Or.inr ⟨a, b, c, ha, hc, hcd⟩

/-- No strictly generated graph has `17, 18, 21, 22, 25` or `26` vertices; the orders up to `28`
are `4, 16, 19, 20, 23, 24, 27, 28`. -/
theorem StrictGenerated.card_ne {D : MarkedGraph} (h : StrictGenerated D) :
    Fintype.card D.V ≠ 17 ∧ Fintype.card D.V ≠ 18 ∧ Fintype.card D.V ≠ 21 ∧
      Fintype.card D.V ≠ 22 ∧ Fintype.card D.V ≠ 25 ∧ Fintype.card D.V ≠ 26 := by
  rcases h.card_eq with h4 | ⟨a, b, c, ha, hc, hcd⟩ <;> omega

end Conjecture30
