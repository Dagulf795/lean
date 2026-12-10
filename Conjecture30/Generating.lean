import Conjecture30.Gluing
import Conjecture30.Examples
import Conjecture30.Family

/-!
# The family `𝒢` and the orders of its members (Lemma 6)

* `MarkedGraph.Iso.isCandidate`, `MarkedGraph.Iso.symm` : being a 4-candidate is invariant under
  isomorphism of marked graphs;
* `opC_opA_isCandidate` : Operation C applied to the output of Operation A (at the apex `y₁` of the
  outer edge `u₁u₂`) gives a 4-candidate;
* `InFamily` : the family `𝒢` of the paper — the marked graphs that have a generating sequence
  every member of which is a 4-candidate; it is contained in `Generated`, so Conjecture 30 also
  fails as formulated in the paper (`conjecture30Family_false`);
* `inFamily_card_realised` : **Lemma 6(iii), realisability**.  For all `a ≥ 1`, `b ≥ 0` and
  `0 ≤ c ≤ a` there is a member of `𝒢` on `4 + 12a + 4b + 3c` vertices;
* `inFamily_card_iff` : **Lemma 6(iii)**.  The orders of the members of `𝒢` are exactly `4` and
  the numbers `4 + 12a + 4b + 3c` with `a ≥ 1`, `b ≥ 0`, `0 ≤ c ≤ a`.
-/

open Finset Sum

namespace Conjecture30

open MarkedGraph

/-! ### 4-candidates are invariant under isomorphism -/

/-- A dihedral relabelling maps consecutive indices to consecutive indices. -/
theorem dih_step : ∀ (s : Bool) (k i : Fin 4),
    dih s k (i + 1) = dih s k i + 1 ∨ dih s k i = dih s k (i + 1) + 1 := by
  decide

namespace MarkedGraph

variable {C D : MarkedGraph}

theorem isOuterEdge_iff_of_iso (e : C.G ≃g D.G) {s : Bool} {k : Fin 4}
    (he : ∀ i, e (C.outer i) = D.outer (dih s k i)) (a b : C.V) :
    D.IsOuterEdge (e a) (e b) ↔ C.IsOuterEdge a b := by
  constructor
  · rintro ⟨j, h⟩
    obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := dih_pair s k j
    · have hj : D.outer j = e (C.outer i) := by rw [he, h1]
      have hj' : D.outer (j + 1) = e (C.outer (i + 1)) := by rw [he, h2]
      rw [hj, hj'] at h
      rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact ⟨i, Or.inl ⟨e.injective ha, e.injective hb⟩⟩
      · exact ⟨i, Or.inr ⟨e.injective hb, e.injective ha⟩⟩
    · have hj : D.outer j = e (C.outer (i + 1)) := by rw [he, h1]
      have hj' : D.outer (j + 1) = e (C.outer i) := by rw [he, h2]
      rw [hj, hj'] at h
      rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact ⟨i, Or.inr ⟨e.injective hb, e.injective ha⟩⟩
      · exact ⟨i, Or.inl ⟨e.injective ha, e.injective hb⟩⟩
  · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [he, he]
      rcases dih_step s k i with h | h
      · exact ⟨dih s k i, Or.inl ⟨rfl, by rw [h]⟩⟩
      · exact ⟨dih s k (i + 1), Or.inr ⟨rfl, by rw [← h]⟩⟩
    · rw [he, he]
      rcases dih_step s k i with h | h
      · exact ⟨dih s k i, Or.inr ⟨rfl, by rw [h]⟩⟩
      · exact ⟨dih s k (i + 1), Or.inl ⟨rfl, by rw [← h]⟩⟩

theorem commonCount_of_iso (e : C.G ≃g D.G) (a b : C.V) :
    D.commonCount (e a) (e b) = C.commonCount a b := by
  unfold commonCount
  refine (card_equiv e.toEquiv fun x => ?_).symm
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨e.map_rel_iff.2 h.1, e.map_rel_iff.2 h.2⟩,
    fun h => ⟨e.map_rel_iff.1 h.1, e.map_rel_iff.1 h.2⟩⟩

/-- Being a 4-candidate is invariant under isomorphism of marked graphs. -/
theorem Iso.isCandidate (h : C ≃m D) (hC : C.IsCandidate) : D.IsCandidate := by
  obtain ⟨e, s, k, he⟩ := h
  have hsurj : ∀ y : D.V, ∃ x, e x = y := e.surjective
  refine { connected := ?_, euler := ?_, edge_inner := ?_, edge_outer := ?_,
           link_connected := ?_, internal_degree := ?_ }
  · exact e.connected_iff.1 hC.connected
  · have h1 := e.card_edgeFinset_eq
    have h2 : Fintype.card C.V = Fintype.card D.V := Fintype.card_congr e.toEquiv
    have h3 := hC.euler
    omega
  · intro x y hxy hno
    obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    rw [commonCount_of_iso]
    exact hC.edge_inner a b (e.map_rel_iff.1 hxy)
      fun ho => hno ((isOuterEdge_iff_of_iso e he a b).2 ho)
  · intro x y hxy ho
    obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    rw [commonCount_of_iso]
    exact hC.edge_outer a b (e.map_rel_iff.1 hxy) ((isOuterEdge_iff_of_iso e he a b).1 ho)
  · intro v x y hx hy
    obtain ⟨c, rfl⟩ := hsurj v
    obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    exact rtg_map e
      (fun p q hpq => (⟨e.map_rel_iff.2 hpq.1, e.map_rel_iff.2 hpq.2.1, e.map_rel_iff.2 hpq.2.2⟩ :
        D.LinkAdj (e c) (e p) (e q)))
      (hC.link_connected c a b (e.map_rel_iff.1 hx) (e.map_rel_iff.1 hy))
  · intro v hv
    obtain ⟨a, rfl⟩ := hsurj v
    rw [e.degree_eq]
    refine hC.internal_degree a ?_
    rintro ⟨i, rfl⟩
    exact hv ⟨dih s k i, (he i).symm⟩

/-- A dihedral relabelling has an inverse. -/
theorem dih_inv : ∀ (s : Bool) (k : Fin 4),
    ∃ (s' : Bool) (k' : Fin 4), ∀ i, dih s' k' (dih s k i) = i := by
  decide

theorem Iso.symm (h : C ≃m D) : D ≃m C := by
  obtain ⟨e, s, k, he⟩ := h
  obtain ⟨s', k', h'⟩ := dih_inv s k
  refine ⟨e.symm, s', k', fun j => ?_⟩
  obtain ⟨i, rfl⟩ := dih_surjective s k j
  rw [← he, h']
  exact e.symm_apply_apply _

end MarkedGraph

/-! ### Operation C applied to the output of Operation A -/

/-- The edges of Operation C between the three new vertices and the ring of Operation A, when
it is applied to `opA X` at the outer edge `u₁u₂`, whose apex is `y₁`:
`u₂' ~ y₁, u₂, u₃`; `u₃' ~ u₃, u₄`; `u₄' ~ u₄, u₁, y₁`. -/
def attCIdx : NewC → NewA → Bool
  | .u2, p => p == .y 0 || p == .u 1 || p == .u 2
  | .u3, p => p == .u 2 || p == .u 3
  | .u4, p => p == .u 3 || p == .u 0 || p == .y 0

/-- The gadget "A, then C": the ring of Operation A without the edge `u₁u₂`, together with the
path of Operation C. -/
def adjAC : NewA ⊕ NewC → NewA ⊕ NewC → Bool
  | inl p, inl q => ringAdj p q && !((p == .u 0 && q == .u 1) || (p == .u 1 && q == .u 0))
  | inl p, inr c => attCIdx c p
  | inr c, inl p => attCIdx c p
  | inr c, inr c' => pathAdj c c'

/-- The gadget "A, then C" as a graph. -/
def graphAC : SimpleGraph (NewA ⊕ NewC) where
  Adj a b := adjAC a b = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel graphAC.Adj := fun a b => inferInstanceAs (Decidable (adjAC a b = true))

/-- The attaching table of the gadget "A, then C": that of Operation A. -/
def attACIdx : NewA ⊕ NewC → Fin 4 → Bool
  | inl p, j => attAIdx p j
  | inr _, _ => false

/-- The attaching relation of the gadget "A, then C". -/
def attAC (X : MarkedGraph) : NewA ⊕ NewC → X.V → Prop
  | inl p, a => attA X p a
  | inr _, _ => False

instance (X : MarkedGraph) (n : NewA ⊕ NewC) (a : X.V) : Decidable (attAC X n a) := by
  cases n <;> unfold attAC <;> infer_instance

theorem attAC_iff (X : MarkedGraph) (n : NewA ⊕ NewC) (a : X.V) :
    attAC X n a ↔ ∃ j, attACIdx n j = true ∧ a = X.outer j := by
  cases n with
  | inl p => exact attA_iff X p a
  | inr c => simp [attAC, attACIdx]

/-- The marked cycle of the gadget "A, then C": `y₁ u₂' u₃' u₄'`. -/
def outerAC : Fin 4 → NewA ⊕ NewC := ![inl (.y 0), inr .u2, inr .u3, inr .u4]

set_option synthInstance.maxSize 1024 in
/-- The gadget "A, then C" satisfies the conditions of `glued_isCandidate`. -/
theorem gadgetAC_good : GoodGadget adjAC attACIdx outerAC (fun _ : Fin 4 => 3) 7 where
  conn := by decide +kernel
  euler := by decide +kernel
  base_edge := by decide +kernel
  cross_edge := by decide +kernel
  new_edge := by decide +kernel
  base_link := by decide +kernel
  new_link := by decide +kernel
  base_degree := by decide +kernel
  new_degree := by decide +kernel

/-- The gadget "A, then C" glued onto `X`. -/
@[reducible] def opAC (X : MarkedGraph) : MarkedGraph :=
  glued X.G graphAC (attAC X) (fun i => inr (outerAC i))
    (fun _ _ h => (by decide : Function.Injective outerAC) (inr_injective h))
    (fun i => (by decide : ∀ i : Fin 4, adjAC (outerAC i) (outerAC (i + 1)) = true) i)

theorem opAC_isCandidate {X : MarkedGraph} (h : X.IsCandidate) (hind : X.OuterInduced) :
    (opAC X).IsCandidate :=
  glued_isCandidate (G := X.G) (H := graphAC) (att := attAC X) _ _ _ (h.isBase hind)
    gadgetAC_good (fun _ _ => Iff.rfl) (attAC_iff X) (fun _ => rfl)

theorem delEdge_adj_of_ne_left {V : Type*} (G : SimpleGraph V) {p q a b : V} (hp : a ≠ p)
    (hq : a ≠ q) : (delEdge G p q).Adj a b ↔ G.Adj a b :=
  ⟨fun h => h.1, fun h => ⟨h, by
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact hp h
    · exact hq h⟩⟩

theorem delEdge_adj_of_ne_right {V : Type*} (G : SimpleGraph V) {p q a b : V} (hp : b ≠ p)
    (hq : b ≠ q) : (delEdge G p q).Adj a b ↔ G.Adj a b :=
  ⟨fun h => h.1, fun h => ⟨h, by
    rintro (⟨-, h⟩ | ⟨-, h⟩)
    · exact hq h
    · exact hp h⟩⟩

theorem adjAC_inl_inl : ∀ p q : NewA, adjAC (inl p) (inl q) = true ↔
    ringAdj p q = true ∧ ¬ ((p = .u 0 ∧ q = .u 1) ∨ (p = .u 1 ∧ q = .u 0)) := by
  decide

theorem attC_opA_inr (X : MarkedGraph) (c : NewC) (p : NewA) :
    attC (opA X) (inr (.y 0)) c (inr p) ↔ attCIdx c p = true := by
  cases c
  · show ((inr p : X.V ⊕ NewA) = inr (.y 0) ∨ (inr p : X.V ⊕ NewA) = inr (.u 1) ∨
      (inr p : X.V ⊕ NewA) = inr (.u 2)) ↔ _
    simp only [Sum.inr.injEq]
    revert p
    decide
  · show ((inr p : X.V ⊕ NewA) = inr (.u 2) ∨ (inr p : X.V ⊕ NewA) = inr (.u 3)) ↔ _
    simp only [Sum.inr.injEq]
    revert p
    decide
  · show ((inr p : X.V ⊕ NewA) = inr (.u 3) ∨ (inr p : X.V ⊕ NewA) = inr (.u 0) ∨
      (inr p : X.V ⊕ NewA) = inr (.y 0)) ↔ _
    simp only [Sum.inr.injEq]
    revert p
    decide

theorem attC_opA_inl (X : MarkedGraph) (c : NewC) (a : X.V) :
    ¬ attC (opA X) (inr (.y 0)) c (inl a) := by
  cases c
  · rintro (h | h | h) <;> exact Sum.inl_ne_inr h
  · rintro (h | h) <;> exact Sum.inl_ne_inr h
  · rintro (h | h | h) <;> exact Sum.inl_ne_inr h

/-- `opC (opA X) y₁` and the gadget "A, then C" glued onto `X` have the same edges. -/
theorem opAC_adj (X : MarkedGraph) (x y : X.V ⊕ (NewA ⊕ NewC)) :
    (opC (opA X) (inr (.y 0))).G.Adj ((Equiv.sumAssoc X.V NewA NewC).symm x)
        ((Equiv.sumAssoc X.V NewA NewC).symm y)
      ↔ (opAC X).G.Adj x y := by
  rcases x with a | p | c <;> rcases y with a' | q | c'
  · show (delEdge (opA X).G (inr (.u 0)) (inr (.u 1))).Adj (inl a) (inl a') ↔ X.G.Adj a a'
    exact delEdge_adj_of_ne_left (opA X).G Sum.inl_ne_inr Sum.inl_ne_inr
  · show (delEdge (opA X).G (inr (.u 0)) (inr (.u 1))).Adj (inl a) (inr q) ↔ attA X q a
    exact delEdge_adj_of_ne_left (opA X).G Sum.inl_ne_inr Sum.inl_ne_inr
  · show attC (opA X) (inr (.y 0)) c' (inl a) ↔ False
    exact ⟨attC_opA_inl X c' a, False.elim⟩
  · show (delEdge (opA X).G (inr (.u 0)) (inr (.u 1))).Adj (inr p) (inl a') ↔ attA X p a'
    exact delEdge_adj_of_ne_right (opA X).G Sum.inl_ne_inr Sum.inl_ne_inr
  · show (ringAdj p q = true ∧
        ¬ (((inr p : X.V ⊕ NewA) = inr (.u 0) ∧ (inr q : X.V ⊕ NewA) = inr (.u 1)) ∨
          ((inr p : X.V ⊕ NewA) = inr (.u 1) ∧ (inr q : X.V ⊕ NewA) = inr (.u 0))))
      ↔ adjAC (inl p) (inl q) = true
    simp only [Sum.inr.injEq]
    exact (adjAC_inl_inl p q).symm
  · show attC (opA X) (inr (.y 0)) c' (inr p) ↔ attCIdx c' p = true
    exact attC_opA_inr X c' p
  · show attC (opA X) (inr (.y 0)) c (inl a') ↔ False
    exact ⟨attC_opA_inl X c a', False.elim⟩
  · show attC (opA X) (inr (.y 0)) c (inr q) ↔ attCIdx c q = true
    exact attC_opA_inr X c q
  · exact Iff.rfl

/-- The gadget "A, then C" glued onto `X` is `opC (opA X) y₁`. -/
theorem opAC_iso (X : MarkedGraph) : opAC X ≃m opC (opA X) (inr (.y 0)) :=
  ⟨{ toEquiv := (Equiv.sumAssoc X.V NewA NewC).symm
     map_rel_iff' := fun {x y} => opAC_adj X x y },
    false, 0, by intro i; fin_cases i <;> rfl⟩

/-- **Lemma 29, structural part, after Operation A.**  If `X` is a 4-candidate with induced outer
cycle, then Operation C applies to `opA X` at the outer edge `u₁u₂`, with apex `y₁`, and gives a
4-candidate. -/
theorem opC_opA_isCandidate {X : MarkedGraph} (h : X.IsCandidate) (hind : X.OuterInduced) :
    (opC (opA X) (inr (.y 0))).IsCandidate :=
  (opAC_iso X).isCandidate (opAC_isCandidate h hind)

theorem opA_apex_zero (X : MarkedGraph) : (opA X).G.Adj (inr (.y 0)) ((opA X).outer 0) := by
  show ringAdj (.y 0) (.u 0) = true
  decide

theorem opA_apex_one (X : MarkedGraph) : (opA X).G.Adj (inr (.y 0)) ((opA X).outer 1) := by
  show ringAdj (.y 0) (.u 1) = true
  decide

theorem opC_opA_outerInduced (X : MarkedGraph) : (opC (opA X) (inr (.y 0))).OuterInduced := by
  constructor
  · show ¬ attC (opA X) (inr (.y 0)) .u3 (inr (.y 0))
    rw [attC_opA_inr]
    decide
  · show ¬ pathAdj .u2 .u4 = true
    decide

/-! ### The family `𝒢` -/

/-- The family `𝒢` of the paper: the marked graphs that have a *generating sequence*, a sequence
of steps by Operations A, B, C starting at the diamond in which every graph is a 4-candidate.
As in the paper, Operations B and C are applied only when the outer cycle is induced, and
Operation C at an outer edge `v₁v₂` with the third vertex `u` of its triangle; isomorphisms
of marked graphs account for the choice of the labelling `v₁v₂v₃v₄` of the outer cycle. -/
inductive InFamily : MarkedGraph → Prop
  | diamond : InFamily diamond
  | iso {C D : MarkedGraph} : InFamily C → C ≃m D → InFamily D
  | opA {C : MarkedGraph} : InFamily C → (opA C).IsCandidate → InFamily (opA C)
  | opB {C : MarkedGraph} : InFamily C → C.OuterInduced → (opB C).IsCandidate →
      InFamily (opB C)
  | opC {C : MarkedGraph} (u : C.V) : InFamily C → C.OuterInduced → C.G.Adj u (C.outer 0) →
      C.G.Adj u (C.outer 1) → (opC C u).IsCandidate → InFamily (opC C u)

/-- Every member of `𝒢` is a 4-candidate. -/
theorem InFamily.isCandidate {D : MarkedGraph} (h : InFamily D) : D.IsCandidate := by
  induction h with
  | diamond => exact diamond_isCandidate
  | iso _ hiso ih => exact hiso.isCandidate ih
  | opA _ hcand _ => exact hcand
  | opB _ _ hcand _ => exact hcand
  | opC u _ _ _ _ hcand _ => exact hcand

/-- `𝒢` is contained in the strict class of `Orders.lean`. -/
theorem InFamily.strictGenerated {D : MarkedGraph} (h : InFamily D) : StrictGenerated D := by
  induction h with
  | diamond => exact StrictGenerated.diamond
  | iso _ hiso ih => exact StrictGenerated.iso ih hiso
  | opA _ _ ih => exact StrictGenerated.opA ih
  | opB _ hind _ ih => exact StrictGenerated.opB ih hind
  | @opC C u _ hind h0 h1 hcand ih =>
    have hu := hind.notMem_range h0 h1
    refine StrictGenerated.opC u ih hind h0 h1 ?_ ?_
    · rw [← opC_degree_inl_outer_zero hu]
      refine hcand.internal_degree _ fun hmem => ?_
      have := opC_inl_mem_range C u hmem
      rw [this] at h0
      exact C.G.irrefl h0
    · rw [← opC_degree_inl_outer_one hu]
      refine hcand.internal_degree _ fun hmem => ?_
      have := opC_inl_mem_range C u hmem
      rw [this] at h1
      exact C.G.irrefl h1

/-- `𝒢` is contained in the class `Generated` used in the main theorems; hence no counterexample
of this development belongs to `𝒢`. -/
theorem InFamily.generated {D : MarkedGraph} (h : InFamily D) : Generated D :=
  h.strictGenerated.generated

/-- Conjecture 30 as it is formulated in the paper: `𝒢` contains every bichromatic-forbidding
4-candidate. -/
def Conjecture30Family : Prop :=
  ∀ C : MarkedGraph, C.IsCandidate → C.BichromaticForbidding → InFamily C

/-- Conjecture 30 is false in the formulation of the paper as well: `𝒢` is contained in
`Generated`. -/
theorem conjecture30Family_false : ¬ Conjecture30Family :=
  fun h => conjecture30_false fun C hc hb => (h C hc hb).generated

/-! ### Lemma 6(iii): the orders of the members of `𝒢` -/

/-- There is a member of `𝒢` with induced outer cycle on `n` vertices. -/
def Realised (n : ℕ) : Prop :=
  ∃ D : MarkedGraph, InFamily D ∧ D.OuterInduced ∧ Fintype.card D.V = n

theorem inFamily_G16 : InFamily G16 := InFamily.opA InFamily.diamond G16_isCandidate

theorem inFamily_G19a : InFamily G19a :=
  InFamily.opC _ inFamily_G16 G16_outerInduced (by decide +kernel) (by decide +kernel)
    G19a_isCandidate

/-- The word `A`. -/
theorem realised_16 : Realised 16 := ⟨G16, inFamily_G16, G16_outerInduced, G16_card⟩

/-- The word `AC`. -/
theorem realised_19 : Realised 19 :=
  ⟨G19a, inFamily_G19a, by decide +kernel, G19a_card⟩

/-- Operation A applies to every member of `𝒢` with induced outer cycle. -/
theorem Realised.stepA {n : ℕ} (h : Realised n) : Realised (n + 12) := by
  obtain ⟨D, hD, hind, hcard⟩ := h
  refine ⟨opA D, InFamily.opA hD (opA_isCandidate hD.isCandidate hind), opA_outerInduced D, ?_⟩
  show Fintype.card (D.V ⊕ NewA) = n + 12
  rw [Fintype.card_sum, card_newA, hcard]

/-- Operation A followed by Operation C applies to every member of `𝒢` with induced outer
cycle. -/
theorem Realised.stepAC {n : ℕ} (h : Realised n) : Realised (n + 15) := by
  obtain ⟨D, hD, hind, hcard⟩ := h
  have hA : InFamily (opA D) := InFamily.opA hD (opA_isCandidate hD.isCandidate hind)
  refine ⟨opC (opA D) (inr (.y 0)),
    InFamily.opC _ hA (opA_outerInduced D) (opA_apex_zero D) (opA_apex_one D)
      (opC_opA_isCandidate hD.isCandidate hind),
    opC_opA_outerInduced D, ?_⟩
  show Fintype.card ((D.V ⊕ NewA) ⊕ NewC) = n + 15
  rw [Fintype.card_sum, Fintype.card_sum, card_newA, card_newC, hcard]

/-- Operation B applies to every member of `𝒢` with induced outer cycle. -/
theorem Realised.stepB {n : ℕ} (h : Realised n) : Realised (n + 4) := by
  obtain ⟨D, hD, hind, hcard⟩ := h
  refine ⟨opB D, InFamily.opB hD hind (opB_isCandidate hD.isCandidate hind),
    opB_outerInduced D, ?_⟩
  show Fintype.card (D.V ⊕ Fin 4) = n + 4
  rw [Fintype.card_sum, Fintype.card_fin, hcard]

/-- The words `(AC)^c A^(a-c)`. -/
theorem realised_ac : ∀ a c : ℕ, 1 ≤ a → c ≤ a → Realised (4 + 12 * a + 3 * c) := by
  intro a
  induction a with
  | zero => intro c h; omega
  | succ a ih =>
    intro c _ hc
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases Nat.eq_zero_or_pos c with rfl | hc0
      · exact realised_16
      · have hc1 : c = 1 := by omega
        subst hc1
        exact realised_19
    · rcases Nat.lt_or_ge c (a + 1) with hlt | hge
      · have e : 4 + 12 * (a + 1) + 3 * c = 4 + 12 * a + 3 * c + 12 := by omega
        rw [e]
        exact (ih c ha (by omega)).stepA
      · have hc' : c = a + 1 := by omega
        subst hc'
        have e : 4 + 12 * (a + 1) + 3 * (a + 1) = 4 + 12 * a + 3 * a + 15 := by omega
        rw [e]
        exact (ih a ha le_rfl).stepAC

/-- The words `(AC)^c A^(a-c) B^b`. -/
theorem realised_abc (a b c : ℕ) (ha : 1 ≤ a) (hc : c ≤ a) :
    Realised (4 + 12 * a + 4 * b + 3 * c) := by
  induction b with
  | zero =>
    have e : 4 + 12 * a + 4 * 0 + 3 * c = 4 + 12 * a + 3 * c := by omega
    rw [e]
    exact realised_ac a c ha hc
  | succ b ih =>
    have e : 4 + 12 * a + 4 * (b + 1) + 3 * c = 4 + 12 * a + 4 * b + 3 * c + 4 := by omega
    rw [e]
    exact ih.stepB

/-- **Lemma 6(iii), realisability.**  For all `a ≥ 1`, `b ≥ 0` and `0 ≤ c ≤ a` there is a member
of `𝒢` on `4 + 12a + 4b + 3c` vertices, namely the one with the generating word
`(AC)^c A^(a-c) B^b`. -/
theorem inFamily_card_realised (a b c : ℕ) (ha : 1 ≤ a) (hc : c ≤ a) :
    ∃ D : MarkedGraph, InFamily D ∧ Fintype.card D.V = 4 + 12 * a + 4 * b + 3 * c := by
  obtain ⟨D, hD, -, hcard⟩ := realised_abc a b c ha hc
  exact ⟨D, hD, hcard⟩

/-- **Lemma 6(iii).**  The orders of the members of `𝒢` are exactly `4` and the numbers
`4 + 12a + 4b + 3c` with `a ≥ 1`, `b ≥ 0` and `0 ≤ c ≤ a`. -/
theorem inFamily_card_iff (n : ℕ) :
    (∃ D : MarkedGraph, InFamily D ∧ Fintype.card D.V = n) ↔
      n = 4 ∨ ∃ a b c : ℕ, 1 ≤ a ∧ c ≤ a ∧ n = 4 + 12 * a + 4 * b + 3 * c := by
  constructor
  · rintro ⟨D, hD, rfl⟩
    exact hD.strictGenerated.card_eq
  · rintro (rfl | ⟨a, b, c, ha, hc, rfl⟩)
    · exact ⟨diamond, InFamily.diamond, Fintype.card_fin 4⟩
    · exact inFamily_card_realised a b c ha hc

end Conjecture30
