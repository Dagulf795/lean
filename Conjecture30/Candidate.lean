import Conjecture30.Certificate
import Conjecture30.Obstruction

/-!
# Operation B preserves 4-candidates

This is the structural part of Lemma 28 of Dvořák–Lidický–Mohar: if `X` is a 4-candidate whose
outer cycle is induced, then `opB X` is a 4-candidate whose outer cycle is induced.
-/

open Finset Sum

namespace Conjecture30

open MarkedGraph

/-! ### Generalities -/

theorem three_le_degree {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v a b c : V} (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ G.degree v := by
  rw [degree_eq_card_filter]
  have h3 : ({a, b, c} : Finset V).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  rw [← h3]
  apply card_le_card
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> simpa

namespace MarkedGraph

variable {C : MarkedGraph}

theorem commonCount_comm (C : MarkedGraph) (a b : C.V) : C.commonCount a b = C.commonCount b a := by
  unfold commonCount
  congr 1
  ext x
  simp [and_comm]

theorem isOuterEdge_comm {a b : C.V} : C.IsOuterEdge a b ↔ C.IsOuterEdge b a := by
  unfold IsOuterEdge
  constructor <;> (rintro ⟨i, h | h⟩ <;> exact ⟨i, by tauto⟩)

/-- In a marked graph with induced marked cycle, the two neighbours of `outer j` on the cycle are
not adjacent. -/
theorem OuterInduced.not_adj (h : C.OuterInduced) (j : Fin 4) :
    ¬ C.G.Adj (C.outer (j + 1)) (C.outer (j - 1)) := by
  obtain ⟨h1, h2⟩ := h
  fin_cases j
  · exact h2
  · exact fun h => h1 h.symm
  · exact fun h => h2 h.symm
  · exact h1

/-- In a triangulated disc with induced boundary cycle, every boundary vertex has degree at least
three: its link is a path joining its two (non-adjacent) neighbours on the boundary. -/
theorem IsDisk.three_le_outerDeg (h : C.IsDisk) (hind : C.OuterInduced) (j : Fin 4) :
    3 ≤ C.outerDeg j := by
  have ha : C.G.Adj (C.outer j) (C.outer (j + 1)) := C.outer_adj j
  have hb : C.G.Adj (C.outer j) (C.outer (j - 1)) := by
    have := C.outer_adj' (j - 1)
    rwa [sub_add_cancel] at this
  have hne : C.outer (j + 1) ≠ C.outer (j - 1) := C.outer_ne (fin4_succ_ne_pred j)
  have hnadj := hind.not_adj j
  rcases Relation.ReflTransGen.cases_head (h.link_connected _ _ _ ha hb) with heq | ⟨c, hc, -⟩
  · exact absurd heq hne
  · refine three_le_degree ha hb hc.2.2 hne (C.G.ne_of_adj hc.1) ?_
    rintro rfl
    exact hnadj hc.1

end MarkedGraph

/-! ### Counting common neighbours in `opB X` -/

section Counts

variable (X : MarkedGraph)

theorem card_attB_pair_outer {a b : X.V} (h : X.IsOuterEdge a b) :
    (univ.filter fun j => attB X j a ∧ attB X j b).card = 1 := by
  obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · simp only [attB, X.outer_injective.eq_iff]
    revert i
    decide
  · simp only [attB, X.outer_injective.eq_iff]
    revert i
    decide

theorem card_attB_pair_not_outer {a b : X.V} (hab : a ≠ b) (h : ¬ X.IsOuterEdge a b) :
    (univ.filter fun j => attB X j a ∧ attB X j b).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro j - ⟨ha, hb⟩
  apply h
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · exact ⟨j, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨j, Or.inr ⟨rfl, rfl⟩⟩
  · exact absurd rfl hab

theorem card_adj_attB_left (i : Fin 4) :
    (univ.filter fun c => X.G.Adj (X.outer i) c ∧ attB X i c).card = 1 := by
  have : (univ.filter fun c => X.G.Adj (X.outer i) c ∧ attB X i c) = {X.outer (i + 1)} := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hadj, rfl | rfl⟩
      · exact absurd hadj X.G.irrefl
      · rfl
    · rintro rfl
      exact ⟨X.outer_adj i, Or.inr rfl⟩
  rw [this, card_singleton]

theorem card_adj_attB_right (i : Fin 4) :
    (univ.filter fun c => X.G.Adj (X.outer (i + 1)) c ∧ attB X i c).card = 1 := by
  have : (univ.filter fun c => X.G.Adj (X.outer (i + 1)) c ∧ attB X i c) = {X.outer i} := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hadj, rfl | rfl⟩
      · rfl
      · exact absurd hadj X.G.irrefl
    · rintro rfl
      exact ⟨X.outer_adj' i, Or.inl rfl⟩
  rw [this, card_singleton]

theorem card_attB_cycle_left (i : Fin 4) :
    (univ.filter fun j => attB X j (X.outer i) ∧ cycle4.Adj i j).card = 1 := by
  simp only [attB, X.outer_injective.eq_iff]
  revert i
  decide

theorem card_attB_cycle_right (i : Fin 4) :
    (univ.filter fun j => attB X j (X.outer (i + 1)) ∧ cycle4.Adj i j).card = 1 := by
  simp only [attB, X.outer_injective.eq_iff]
  revert i
  decide

theorem card_attB_inter (i : Fin 4) :
    (univ.filter fun c => attB X i c ∧ attB X (i + 1) c).card = 1 := by
  have : (univ.filter fun c => attB X i c ∧ attB X (i + 1) c) = {X.outer (i + 1)} := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact attB_inter X h1 h2
    · rintro rfl
      exact ⟨Or.inr rfl, Or.inl rfl⟩
  rw [this, card_singleton]

theorem cycle4_common : ∀ i j : Fin 4, cycle4.Adj i j →
    (univ.filter fun m => cycle4.Adj i m ∧ cycle4.Adj j m).card = 0 := by
  decide

/-- Common neighbours of two old vertices. -/
theorem opB_commonCount_inl_inl (a b : X.V) :
    (opB X).commonCount (inl a) (inl b)
      = X.commonCount a b + (univ.filter fun j => attB X j a ∧ attB X j b).card := by
  unfold commonCount
  rw [card_filter_sum]
  rfl

/-- Common neighbours of an old vertex and a new vertex. -/
theorem opB_commonCount_inl_inr (a : X.V) (i : Fin 4) :
    (opB X).commonCount (inl a) (inr i)
      = (univ.filter fun c => X.G.Adj a c ∧ attB X i c).card
        + (univ.filter fun j => attB X j a ∧ cycle4.Adj i j).card := by
  unfold commonCount
  rw [card_filter_sum]
  rfl

/-- Common neighbours of two new vertices. -/
theorem opB_commonCount_inr_inr (i j : Fin 4) :
    (opB X).commonCount (inr i) (inr j)
      = (univ.filter fun c => attB X i c ∧ attB X j c).card
        + (univ.filter fun m => cycle4.Adj i m ∧ cycle4.Adj j m).card := by
  unfold commonCount
  rw [card_filter_sum]
  rfl

theorem opB_commonCount_attB {a : X.V} {i : Fin 4} (h : attB X i a) :
    (opB X).commonCount (inl a) (inr i) = 2 := by
  rw [opB_commonCount_inl_inr]
  rcases h with rfl | rfl
  · rw [card_adj_attB_left, card_attB_cycle_left]
  · rw [card_adj_attB_right, card_attB_cycle_right]

theorem opB_isOuterEdge_inr {i j : Fin 4} (h : cycle4.Adj i j) :
    (opB X).IsOuterEdge (inr i) (inr j) := by
  rcases h with rfl | rfl
  · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨j, Or.inr ⟨rfl, rfl⟩⟩

theorem opB_not_isOuterEdge_inl_left (a : X.V) (y : X.V ⊕ Fin 4) :
    ¬ (opB X).IsOuterEdge (inl a) y := by
  rintro ⟨i, ⟨h, -⟩ | ⟨-, h⟩⟩ <;> simp at h

theorem opB_not_isOuterEdge_inl_right (x : X.V ⊕ Fin 4) (a : X.V) :
    ¬ (opB X).IsOuterEdge x (inl a) := by
  rintro ⟨i, ⟨-, h⟩ | ⟨h, -⟩⟩ <;> simp at h

/-- The sum of all degrees increases by `24`: twelve new edges. -/
theorem opB_sum_degree : ∑ y, (opB X).G.degree y = ∑ a, X.G.degree a + 24 := by
  rw [Fintype.sum_sum_type]
  have h1 : ∀ a : X.V, (opB X).G.degree (inl a)
      = X.G.degree a + (univ.filter fun i => attB X i a).card :=
    fun a => glue_degree_inl _ _ _ a
  have h2 : ∀ i : Fin 4, (opB X).G.degree (inr i) = 4 := opB_outerDeg X
  have h3 : ∑ a : X.V, (univ.filter fun i => attB X i a).card = 8 := by
    simp only [card_filter]
    rw [sum_comm]
    have : ∀ i : Fin 4, ∑ a : X.V, (if attB X i a then 1 else 0) = 2 := fun i => by
      rw [← card_filter]
      exact card_filter_eq_two (X.outer_ne (fin4_ne_succ i))
    simp [this]
  simp only [h1, h2, sum_add_distrib, h3, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

end Counts

/-! ### Links in `opB X` -/

section Links

variable (X : MarkedGraph)

/-- Every neighbour of an old vertex `x` in `opB X` is joined, inside the link of `x`, to an old
neighbour of `x`. -/
theorem opB_link_anchor (x : X.V) (n : X.V ⊕ Fin 4) (hn : (opB X).G.Adj (inl x) n) :
    ∃ a, X.G.Adj x a ∧ Relation.ReflTransGen ((opB X).LinkAdj (inl x)) n (inl a) := by
  rcases n with a | i
  · exact ⟨a, hn, Relation.ReflTransGen.refl⟩
  · have hn' : attB X i x := hn
    rcases hn' with rfl | rfl
    · exact ⟨X.outer (i + 1), X.outer_adj i, Relation.ReflTransGen.single
        ⟨(Or.inr rfl : attB X i (X.outer (i + 1))), (Or.inl rfl : attB X i (X.outer i)),
          X.outer_adj i⟩⟩
    · exact ⟨X.outer i, X.outer_adj' i, Relation.ReflTransGen.single
        ⟨(Or.inl rfl : attB X i (X.outer i)), (Or.inr rfl : attB X i (X.outer (i + 1))),
          X.outer_adj' i⟩⟩

theorem opB_link_connected_inl (h : X.IsDisk) (x : X.V) (n₁ n₂ : X.V ⊕ Fin 4)
    (h₁ : (opB X).G.Adj (inl x) n₁) (h₂ : (opB X).G.Adj (inl x) n₂) :
    Relation.ReflTransGen ((opB X).LinkAdj (inl x)) n₁ n₂ := by
  obtain ⟨a₁, ha₁, r₁⟩ := opB_link_anchor X x n₁ h₁
  obtain ⟨a₂, ha₂, r₂⟩ := opB_link_anchor X x n₂ h₂
  have mid : Relation.ReflTransGen ((opB X).LinkAdj (inl x)) (inl a₁) (inl a₂) :=
    rtg_map inl (fun p q hpq => (⟨hpq.1, hpq.2.1, hpq.2.2⟩ : (opB X).LinkAdj (inl x) (inl p) (inl q)))
      (h.link_connected x a₁ a₂ ha₁ ha₂)
  exact (r₁.trans mid).trans (rtg_symm (fun _ _ => linkAdj_symm) r₂)

/-- Every neighbour of a new vertex `uᵢ` is joined to `vᵢ` inside the link of `uᵢ`; the link is
the path `uᵢ₋₁ vᵢ vᵢ₊₁ uᵢ₊₁`. -/
theorem opB_link_root_inr (i : Fin 4) (n : X.V ⊕ Fin 4) (hn : (opB X).G.Adj (inr i) n) :
    Relation.ReflTransGen ((opB X).LinkAdj (inr i)) (inl (X.outer i)) n := by
  have step1 : (opB X).LinkAdj (inr i) (inl (X.outer i)) (inl (X.outer (i + 1))) :=
    ⟨X.outer_adj i, (Or.inl rfl : attB X i (X.outer i)), (Or.inr rfl : attB X i (X.outer (i + 1)))⟩
  rcases n with a | j
  · have hn' : attB X i a := hn
    rcases hn' with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single step1
  · have hn' : cycle4.Adj i j := hn
    rcases hn' with rfl | rfl
    · -- `j = i + 1`
      have step2 : (opB X).LinkAdj (inr i) (inl (X.outer (i + 1))) (inr (i + 1)) :=
        ⟨(Or.inl rfl : attB X (i + 1) (X.outer (i + 1))),
          (Or.inr rfl : attB X i (X.outer (i + 1))), (Or.inl rfl : cycle4.Adj i (i + 1))⟩
      exact (Relation.ReflTransGen.single step1).tail step2
    · -- `i = j + 1`
      exact Relation.ReflTransGen.single
        ⟨(Or.inr rfl : attB X j (X.outer (j + 1))),
          (Or.inl rfl : attB X (j + 1) (X.outer (j + 1))), (Or.inr rfl : cycle4.Adj (j + 1) j)⟩

theorem opB_link_connected_inr (i : Fin 4) (n₁ n₂ : X.V ⊕ Fin 4)
    (h₁ : (opB X).G.Adj (inr i) n₁) (h₂ : (opB X).G.Adj (inr i) n₂) :
    Relation.ReflTransGen ((opB X).LinkAdj (inr i)) n₁ n₂ :=
  (rtg_symm (fun _ _ => linkAdj_symm) (opB_link_root_inr X i n₁ h₁)).trans
    (opB_link_root_inr X i n₂ h₂)

end Links

/-! ### The main statements -/

theorem opB_outerInduced (X : MarkedGraph) : (opB X).OuterInduced := by
  constructor
  · show ¬ cycle4.Adj 0 2
    decide
  · show ¬ cycle4.Adj 1 3
    decide

theorem opB_connected {X : MarkedGraph} (h : X.G.Connected) : (opB X).G.Connected := by
  have : Nonempty (X.V ⊕ Fin 4) := ⟨inl (X.outer 0)⟩
  let f : X.G →g (opB X).G := ⟨inl, fun hab => hab⟩
  have key : ∀ y, (opB X).G.Reachable (inl (X.outer 0)) y := by
    rintro (a | i)
    · exact (h.preconnected (X.outer 0) a).map f
    · exact ((h.preconnected (X.outer 0) (X.outer i)).map f).trans
        (SimpleGraph.Adj.reachable (Or.inl rfl : attB X i (X.outer i)))
  exact ⟨fun u v => (key u).symm.trans (key v)⟩

/-- Operation B preserves triangulated discs. -/
theorem opB_isDisk {X : MarkedGraph} (h : X.IsDisk) : (opB X).IsDisk where
  connected := opB_connected h.connected
  euler := by
    have h1 := (opB X).G.sum_degrees_eq_twice_card_edges
    have h2 := X.G.sum_degrees_eq_twice_card_edges
    have h3 := opB_sum_degree X
    have h4 := h.euler
    have h5 : Fintype.card (opB X).V = Fintype.card X.V + 4 := by simp
    omega
  edge_inner := by
    rintro (a | i) (b | j) hadj hno
    · have hab : X.G.Adj a b := hadj
      rw [opB_commonCount_inl_inl]
      by_cases ho : X.IsOuterEdge a b
      · rw [h.edge_outer a b hab ho, card_attB_pair_outer X ho]
      · rw [h.edge_inner a b hab ho, card_attB_pair_not_outer X (X.G.ne_of_adj hab) ho]
    · exact opB_commonCount_attB X hadj
    · rw [commonCount_comm]
      exact opB_commonCount_attB X hadj
    · exact absurd (opB_isOuterEdge_inr X hadj) hno
  edge_outer := by
    rintro (a | i) (b | j) hadj ho
    · exact absurd ho (opB_not_isOuterEdge_inl_left X a _)
    · exact absurd ho (opB_not_isOuterEdge_inl_left X a _)
    · exact absurd ho (opB_not_isOuterEdge_inl_right X _ b)
    · have hij : cycle4.Adj i j := hadj
      rw [opB_commonCount_inr_inr, cycle4_common i j hij]
      rcases hij with rfl | rfl
      · rw [card_attB_inter]
      · have := card_attB_inter X j
        simp only [and_comm] at this ⊢
        rw [this]
  link_connected := by
    rintro (x | i) n₁ n₂ h₁ h₂
    · exact opB_link_connected_inl X h x n₁ n₂ h₁ h₂
    · exact opB_link_connected_inr X i n₁ n₂ h₁ h₂

/-- **Lemma 28, structural part.**  If `X` is a 4-candidate with induced outer cycle, then `opB X`
is a 4-candidate. -/
theorem opB_isCandidate {X : MarkedGraph} (h : X.IsCandidate) (hind : X.OuterInduced) :
    (opB X).IsCandidate where
  toIsDisk := opB_isDisk h.toIsDisk
  internal_degree := by
    rintro (a | i) hv
    · by_cases ha : a ∈ Set.range X.outer
      · obtain ⟨j, rfl⟩ := ha
        rw [opB_degree_inl_outer]
        have := h.toIsDisk.three_le_outerDeg hind j
        omega
      · rw [opB_degree_inl_of_notMem X ha]
        exact h.internal_degree a ha
    · exact absurd ⟨i, rfl⟩ hv

end Conjecture30
