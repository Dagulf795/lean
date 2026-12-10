import Conjecture30.Candidate
import Conjecture30.Structure

/-!
# Gluing a gadget onto a triangulated disc

Operations A, B and D (the annulus), and the composite "A then C", all have the same shape: a
fixed finite graph `H` (the *gadget*) is glued onto a triangulated disc `G` along the boundary
cycle `b₀ … b_{k-1}` of `G`, each gadget vertex being joined to a prescribed set of boundary
vertices, and a 4-cycle of the gadget becomes the new boundary.

This file proves once and for all that the result is a 4-candidate, provided that

* `G` is a triangulated disc with induced boundary cycle, internal vertices of degree at least
  five and boundary vertices of degree at least `d i` (`IsBase`), and
* the gadget satisfies finitely many conditions (`GoodGadget`), all of which are decidable and are
  checked by evaluation for each concrete gadget.

The main statement is `glued_isCandidate`.
-/

open Finset Sum

namespace Conjecture30

open MarkedGraph

set_option linter.unusedSectionVars false

/-! ### Reachability by iteration -/

section Reach

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Add to `acc` every element related to an element of `acc`. -/
def expand (r : α → α → Bool) (acc : Finset α) : Finset α :=
  acc ∪ univ.filter fun x => ∃ y ∈ acc, r y x = true

/-- The elements reached from `acc` in at most `n` steps of `r`. -/
def reach (r : α → α → Bool) : ℕ → Finset α → Finset α
  | 0, acc => acc
  | n + 1, acc => reach r n (expand r acc)

theorem rtg_of_mem_reach (r : α → α → Bool) (a : α) (n : ℕ) :
    ∀ acc : Finset α, (∀ x ∈ acc, Relation.ReflTransGen (fun x y => r x y = true) a x) →
      ∀ x ∈ reach r n acc, Relation.ReflTransGen (fun x y => r x y = true) a x := by
  induction n with
  | zero => exact fun acc h x hx => h x hx
  | succ n ih =>
    intro acc h x hx
    refine ih (expand r acc) (fun z hz => ?_) x hx
    rcases mem_union.mp hz with hz | hz
    · exact h z hz
    · obtain ⟨y, hy, hyz⟩ := (mem_filter.mp hz).2
      exact (h y hy).tail hyz

/-- Everything in `reach r n {a}` is joined to `a` by a chain of `r`-steps. -/
theorem rtg_of_reach {r : α → α → Bool} {n : ℕ} {a x : α} (h : x ∈ reach r n {a}) :
    Relation.ReflTransGen (fun x y => r x y = true) a x :=
  rtg_of_mem_reach r a n {a} (fun x hx => by rw [mem_singleton.mp hx]) x h

theorem card_filter_congr' {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p x ↔ q x) : (univ.filter p).card = (univ.filter q).card :=
  congrArg card (filter_congr fun x _ => h x)

end Reach

/-! ### The graph being extended -/

/-- `G` is a triangulated disc whose boundary is the induced cycle `b 0, …, b (k - 1)`, every
internal vertex has degree at least five, and the boundary vertex `b i` has degree at least
`d i`. -/
structure IsBase {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} [NeZero k] (b : Fin k → V) (d : Fin k → ℕ) : Prop where
  inj : Function.Injective b
  adj : ∀ i, G.Adj (b i) (b (i + 1))
  induced : ∀ i j, G.Adj (b i) (b j) → j = i + 1 ∨ i = j + 1
  connected : G.Connected
  euler : G.edgeFinset.card + (3 + k) = 3 * Fintype.card V
  edge_inner : ∀ a c, G.Adj a c →
    ¬ (∃ i, (a = b i ∧ c = b (i + 1)) ∨ (c = b i ∧ a = b (i + 1))) →
    (univ.filter fun x => G.Adj a x ∧ G.Adj c x).card = 2
  edge_outer : ∀ a c, G.Adj a c →
    (∃ i, (a = b i ∧ c = b (i + 1)) ∨ (c = b i ∧ a = b (i + 1))) →
    (univ.filter fun x => G.Adj a x ∧ G.Adj c x).card = 1
  link_connected : ∀ v a c, G.Adj v a → G.Adj v c →
    Relation.ReflTransGen (fun x y => G.Adj x y ∧ G.Adj v x ∧ G.Adj v y) a c
  internal_degree : ∀ v, v ∉ Set.range b → 5 ≤ G.degree v
  boundary_degree : ∀ i, d i ≤ G.degree (b i)

/-- A pair of indices of a 4-cycle is equal, consecutive, or a diagonal. -/
theorem fin4_pair : ∀ i j : Fin 4, (j = i + 1 ∨ i = j + 1) ∨ i = j ∨
    (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by
  decide

/-- A 4-candidate with induced outer cycle is a base; its outer vertices have degree at least
three. -/
theorem MarkedGraph.IsCandidate.isBase {C : MarkedGraph} (h : C.IsCandidate)
    (hind : C.OuterInduced) : IsBase C.G C.outer (fun _ => 3) where
  inj := C.outer_injective
  adj := C.outer_adj
  induced := by
    intro i j hij
    rcases fin4_pair i j with h | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact absurd hij C.G.irrefl
    · exact absurd hij hind.1
    · exact absurd hij.symm hind.1
    · exact absurd hij hind.2
    · exact absurd hij.symm hind.2
  connected := h.connected
  euler := h.euler
  edge_inner := h.edge_inner
  edge_outer := h.edge_outer
  link_connected := h.link_connected
  internal_degree := h.internal_degree
  boundary_degree := h.toIsDisk.three_le_outerDeg hind

theorem fin5_succ_ne_pred : ∀ j : Fin 5, j + 1 ≠ j - 1 := by decide

theorem fin5_not_chord : ∀ j : Fin 5, ¬ (j - 1 = j + 1 + 1 ∨ j + 1 = j - 1 + 1) := by decide

/-- In a 5-candidate with induced outer cycle, every outer vertex has degree at least three. -/
theorem MarkedGraph5.IsCandidate.three_le_degree_outer {F : MarkedGraph5} (h : F.IsCandidate)
    (hind : F.OuterInduced) (j : Fin 5) : 3 ≤ F.G.degree (F.outer j) := by
  have ha : F.G.Adj (F.outer j) (F.outer (j + 1)) := F.outer_adj j
  have hb : F.G.Adj (F.outer j) (F.outer (j - 1)) := by
    have := (F.outer_adj (j - 1)).symm
    rwa [sub_add_cancel] at this
  have hne : F.outer (j + 1) ≠ F.outer (j - 1) := F.outer_ne (fin5_succ_ne_pred j)
  have hnadj : ¬ F.G.Adj (F.outer (j + 1)) (F.outer (j - 1)) :=
    fun hadj => fin5_not_chord j (hind _ _ hadj)
  rcases Relation.ReflTransGen.cases_head (h.link_connected _ _ _ ha hb) with heq | ⟨c, hc, -⟩
  · exact absurd heq hne
  · refine three_le_degree ha hb hc.2.2 hne (F.G.ne_of_adj hc.1) ?_
    rintro rfl
    exact hnadj hc.1

/-- A 5-candidate with induced outer cycle in which `v₃` has degree at least four is a base. -/
theorem MarkedGraph5.IsCandidate.isBase {F : MarkedGraph5} (h : F.IsCandidate)
    (hind : F.OuterInduced) (h3 : 4 ≤ F.G.degree (F.outer 2)) :
    IsBase F.G F.outer (fun i => if i = 2 then 4 else 3) where
  inj := F.outer_injective
  adj := F.outer_adj
  induced := hind
  connected := h.connected
  euler := h.euler
  edge_inner := h.edge_inner
  edge_outer := h.edge_outer
  link_connected := h.link_connected
  internal_degree := h.internal_degree
  boundary_degree := by
    intro i
    by_cases hi : i = 2
    · rw [ite_eq_left hi, hi]
      exact h3
    · rw [ite_eq_right hi]
      exact h.three_le_degree_outer hind i

/-! ### Gadgets -/

section Gadget

variable {W : Type} {k : ℕ} [NeZero k] (adj : W → W → Bool) (t : W → Fin k → Bool)

/-- The neighbours of the gadget vertex `n` in the glued graph; `inl j` stands for the boundary
vertex `b j` of the base. -/
def nbrB (n : W) : Fin k ⊕ W → Bool
  | inl j => t n j
  | inr m => adj n m

/-- Adjacency in the link of the gadget vertex `n` in the glued graph. -/
def linkB (n : W) : Fin k ⊕ W → Fin k ⊕ W → Bool
  | inl i, inl j => (j == i + 1 || i == j + 1) && t n i && t n j
  | inl i, inr m => t m i && t n i && adj n m
  | inr m, inl i => t m i && adj n m && t n i
  | inr m, inr l => adj m l && adj n m && adj n l

/-- The conditions on a gadget with adjacency `adj`, attaching table `t` (the gadget vertex `n` is
joined to the boundary vertex `b j` when `t n j`) and new marked cycle `o` under which gluing it
onto a base with boundary degrees at least `d` gives a 4-candidate.  All of them are decidable;
`N` bounds the length of the paths searched for. -/
structure GoodGadget [Fintype W] [DecidableEq W] (o : Fin 4 → W) (d : Fin k → ℕ) (N : ℕ) :
    Prop where
  /-- every gadget vertex is joined by a path to a vertex attached to the base -/
  conn : ∀ n, ∃ m, (∃ j, t m j = true) ∧ n ∈ reach adj N {m}
  /-- Euler's formula -/
  euler : 2 * ∑ n, (univ.filter fun j => t n j = true).card
      + ∑ n, (univ.filter fun m => adj n m = true).card + 8 = 6 * Fintype.card W + 2 * k
  /-- every boundary edge of the base lies in one new triangle -/
  base_edge : ∀ i, (univ.filter fun n => t n i = true ∧ t n (i + 1) = true).card = 1
  /-- every edge between the base and the gadget lies in two triangles -/
  cross_edge : ∀ n i, t n i = true →
      (univ.filter fun j => t n j = true ∧ (j = i + 1 ∨ i = j + 1)).card
        + (univ.filter fun m => t m i = true ∧ adj n m = true).card = 2
  /-- every edge of the gadget lies in two triangles, or in one if it is on the new boundary -/
  new_edge : ∀ n m, adj n m = true →
      (univ.filter fun j => t n j = true ∧ t m j = true).card
        + (univ.filter fun l => adj n l = true ∧ adj m l = true).card
        = if (∃ i, (n = o i ∧ m = o (i + 1)) ∨ (m = o i ∧ n = o (i + 1))) then 1 else 2
  /-- in the link of a boundary vertex of the base, every gadget vertex is joined to a gadget
  vertex that is adjacent to a neighbouring boundary vertex -/
  base_link : ∀ i n, t n i = true →
      ∃ m, (∃ j, t m j = true ∧ (j = i + 1 ∨ i = j + 1)) ∧ t m i = true ∧
        n ∈ reach (fun p q => adj p q && t p i && t q i) N {m}
  /-- the link of every gadget vertex is connected -/
  new_link : ∀ n y y', nbrB adj t n y = true → nbrB adj t n y' = true →
      y' ∈ reach (linkB adj t n) N {y}
  /-- the boundary vertices of the base get degree at least five -/
  base_degree : ∀ i, 5 ≤ d i + (univ.filter fun n => t n i = true).card
  /-- the gadget vertices off the new boundary have degree at least five -/
  new_degree : ∀ n, (∀ i, o i ≠ n) →
      5 ≤ (univ.filter fun j => t n j = true).card + (univ.filter fun m => adj n m = true).card

end Gadget

/-! ### The glued graph -/

section Glue

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The marked graph obtained by gluing `H` onto `G` along `att`, with marked cycle `outer`. -/
@[reducible] def glued (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    [DecidableRel H.Adj] (att : W → V → Prop) [∀ n a, Decidable (att n a)]
    (outer : Fin 4 → V ⊕ W) (hinj : Function.Injective outer)
    (hadj : ∀ i, (glue G H att).Adj (outer i) (outer (i + 1))) : MarkedGraph where
  V := V ⊕ W
  G := glue G H att
  outer := outer
  outer_injective := hinj
  outer_adj := hadj

variable {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
  {att : W → V → Prop} [∀ n a, Decidable (att n a)]
  {k : ℕ} [NeZero k] {b : Fin k → V} {d : Fin k → ℕ}
  {adj : W → W → Bool} {t : W → Fin k → Bool} {o : Fin 4 → W} {N : ℕ}

/-! #### Counting -/

theorem att_boundary (hb : Function.Injective b)
    (hatt : ∀ n a, att n a ↔ ∃ j, t n j = true ∧ a = b j) (n : W) (j : Fin k) :
    att n (b j) ↔ t n j = true := by
  rw [hatt]
  constructor
  · rintro ⟨j', hj', e⟩
    rwa [hb e]
  · exact fun h => ⟨j, h, rfl⟩

theorem card_filter_att (hb : Function.Injective b)
    (hatt : ∀ n a, att n a ↔ ∃ j, t n j = true ∧ a = b j) (n : W) (p : V → Prop)
    [DecidablePred p] :
    (univ.filter fun a => att n a ∧ p a).card
      = (univ.filter fun j => t n j = true ∧ p (b j)).card := by
  have e : (univ.filter fun a => att n a ∧ p a)
      = (univ.filter fun j => t n j = true ∧ p (b j)).map ⟨b, hb⟩ := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨j, hj, rfl⟩ := (hatt n a).1 h1
      exact ⟨j, ⟨hj, h2⟩, rfl⟩
    · rintro ⟨j, ⟨hj, h2⟩, rfl⟩
      exact ⟨(hatt n _).2 ⟨j, hj, rfl⟩, h2⟩
  rw [e, card_map]

theorem card_att (hb : Function.Injective b)
    (hatt : ∀ n a, att n a ↔ ∃ j, t n j = true ∧ a = b j) (n : W) :
    (univ.filter fun a => att n a).card = (univ.filter fun j => t n j = true).card := by
  have e : (univ.filter fun a => att n a)
      = (univ.filter fun j => t n j = true).map ⟨b, hb⟩ := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro h1
      obtain ⟨j, hj, rfl⟩ := (hatt n a).1 h1
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact (hatt n _).2 ⟨j, hj, rfl⟩
  rw [e, card_map]

theorem sum_card_att (hb : Function.Injective b)
    (hatt : ∀ n a, att n a ↔ ∃ j, t n j = true ∧ a = b j) :
    ∑ a : V, (univ.filter fun n => att n a).card
      = ∑ n : W, (univ.filter fun j => t n j = true).card :=
  calc ∑ a : V, (univ.filter fun n => att n a).card
      = ∑ a : V, ∑ n : W, (if att n a then 1 else 0) := by simp only [card_filter]
    _ = ∑ n : W, ∑ a : V, (if att n a then 1 else 0) := sum_comm
    _ = ∑ n : W, (univ.filter fun a => att n a).card := by simp only [card_filter]
    _ = _ := sum_congr rfl fun n _ => card_att hb hatt n

theorem degree_eq_adj (hH : ∀ n m, H.Adj n m ↔ adj n m = true) (n : W) :
    H.degree n = (univ.filter fun m => adj n m = true).card := by
  rw [degree_eq_card_filter]
  exact card_filter_congr' fun m => hH n m

/-- The sum of all degrees of the glued graph. -/
theorem glue_sum_degree (hb : Function.Injective b) (hH : ∀ n m, H.Adj n m ↔ adj n m = true)
    (hatt : ∀ n a, att n a ↔ ∃ j, t n j = true ∧ a = b j) :
    ∑ y, (glue G H att).degree y = ∑ a, G.degree a
      + (2 * ∑ n, (univ.filter fun j => t n j = true).card
        + ∑ n, (univ.filter fun m => adj n m = true).card) := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ a : V, (glue G H att).degree (inl a)
      = ∑ a, G.degree a + ∑ n, (univ.filter fun j => t n j = true).card := by
    rw [← sum_card_att hb hatt, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => glue_degree_inl _ _ _ a
  have h2 : ∑ n : W, (glue G H att).degree (inr n)
      = ∑ n, (univ.filter fun j => t n j = true).card
        + ∑ n, (univ.filter fun m => adj n m = true).card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [glue_degree_inr, card_att hb hatt, degree_eq_adj hH]
  omega

variable (outer : Fin 4 → V ⊕ W) (hinj : Function.Injective outer)
  (hadj : ∀ i, (glue G H att).Adj (outer i) (outer (i + 1)))

/-- New common neighbours of two adjacent vertices of the base. -/
theorem card_att_pair (hb : Function.Injective b)
    (hind : ∀ i j, G.Adj (b i) (b j) → j = i + 1 ∨ i = j + 1)
    (hatt : ∀ n a, att n a ↔ ∃ j, t n j = true ∧ a = b j)
    (hbase : ∀ i, (univ.filter fun n => t n i = true ∧ t n (i + 1) = true).card = 1)
    {a c : V} (hac : G.Adj a c) :
    (univ.filter fun n => att n a ∧ att n c).card
      = if (∃ i, (a = b i ∧ c = b (i + 1)) ∨ (c = b i ∧ a = b (i + 1))) then 1 else 0 := by
  split_ifs with h
  · obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · exact (card_filter_congr' fun n => by
        rw [att_boundary hb hatt, att_boundary hb hatt]).trans (hbase i)
    · exact (card_filter_congr' fun n => by
        rw [att_boundary hb hatt, att_boundary hb hatt, and_comm]).trans (hbase i)
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro n - ⟨ha, hc⟩
    obtain ⟨i, -, rfl⟩ := (hatt n a).1 ha
    obtain ⟨j, -, rfl⟩ := (hatt n c).1 hc
    rcases hind i j hac with rfl | rfl
    · exact h ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    · exact h ⟨j, Or.inr ⟨rfl, rfl⟩⟩

theorem glued_commonCount_inl_inl (a c : V) :
    (glued G H att outer hinj hadj).commonCount (inl a) (inl c)
      = (univ.filter fun x => G.Adj a x ∧ G.Adj c x).card
        + (univ.filter fun n => att n a ∧ att n c).card := by
  unfold MarkedGraph.commonCount
  rw [card_filter_sum]
  rfl

/-- An edge between the base and the gadget lies in exactly two triangles. -/
theorem glued_commonCount_cross (hG : IsBase G b d) (hH : ∀ n m, H.Adj n m ↔ adj n m = true)
    (hatt : ∀ n a, att n a ↔ ∃ j, t n j = true ∧ a = b j) (hg : GoodGadget adj t o d N)
    {a : V} {n : W} (h : att n a) :
    (glued G H att outer hinj hadj).commonCount (inl a) (inr n) = 2 := by
  obtain ⟨i, hi, rfl⟩ := (hatt n a).1 h
  have e0 : (glued G H att outer hinj hadj).commonCount (inl (b i)) (inr n)
      = (univ.filter fun c => G.Adj (b i) c ∧ att n c).card
        + (univ.filter fun m => att m (b i) ∧ H.Adj n m).card := by
    unfold MarkedGraph.commonCount
    rw [card_filter_sum]
    rfl
  have e1 : (univ.filter fun c => G.Adj (b i) c ∧ att n c).card
      = (univ.filter fun j => t n j = true ∧ (j = i + 1 ∨ i = j + 1)).card :=
    calc (univ.filter fun c => G.Adj (b i) c ∧ att n c).card
        = (univ.filter fun c => att n c ∧ G.Adj (b i) c).card :=
          card_filter_congr' fun c => and_comm
      _ = (univ.filter fun j => t n j = true ∧ G.Adj (b i) (b j)).card :=
          card_filter_att hG.inj hatt n (fun c => G.Adj (b i) c)
      _ = _ := card_filter_congr' fun j => and_congr_right fun _ =>
          ⟨hG.induced i j, fun h => by
            rcases h with rfl | rfl
            · exact hG.adj i
            · exact (hG.adj j).symm⟩
  have e2 : (univ.filter fun m => att m (b i) ∧ H.Adj n m).card
      = (univ.filter fun m => t m i = true ∧ adj n m = true).card :=
    card_filter_congr' fun m => and_congr (att_boundary hG.inj hatt m i) (hH n m)
  rw [e0, e1, e2]
  exact hg.cross_edge n i hi

/-- Common neighbours of two gadget vertices. -/
theorem glued_commonCount_new (hG : IsBase G b d) (hH : ∀ n m, H.Adj n m ↔ adj n m = true)
    (hatt : ∀ n a, att n a ↔ ∃ j, t n j = true ∧ a = b j) (n m : W) :
    (glued G H att outer hinj hadj).commonCount (inr n) (inr m)
      = (univ.filter fun j => t n j = true ∧ t m j = true).card
        + (univ.filter fun l => adj n l = true ∧ adj m l = true).card := by
  have e0 : (glued G H att outer hinj hadj).commonCount (inr n) (inr m)
      = (univ.filter fun c => att n c ∧ att m c).card
        + (univ.filter fun l => H.Adj n l ∧ H.Adj m l).card := by
    unfold MarkedGraph.commonCount
    rw [card_filter_sum]
    rfl
  rw [e0, card_filter_att hG.inj hatt n (fun c => att m c)]
  congr 1
  · exact card_filter_congr' fun j => and_congr_right fun _ => att_boundary hG.inj hatt m j
  · exact card_filter_congr' fun l => and_congr (hH n l) (hH m l)

/-! #### The marked cycle -/

theorem glued_isOuterEdge_inr (houter : ∀ i, outer i = inr (o i)) (n m : W) :
    (glued G H att outer hinj hadj).IsOuterEdge (inr n) (inr m)
      ↔ ∃ i, (n = o i ∧ m = o (i + 1)) ∨ (m = o i ∧ n = o (i + 1)) := by
  show (∃ i, (inr n = outer i ∧ inr m = outer (i + 1)) ∨
    (inr m = outer i ∧ inr n = outer (i + 1))) ↔ _
  simp only [houter, Sum.inr.injEq]

theorem glued_not_isOuterEdge_left (houter : ∀ i, outer i = inr (o i)) (a : V) (y : V ⊕ W) :
    ¬ (glued G H att outer hinj hadj).IsOuterEdge (inl a) y := by
  rintro ⟨i, ⟨h, -⟩ | ⟨-, h⟩⟩
  · have h' : inl a = outer i := h
    rw [houter] at h'
    exact Sum.inl_ne_inr h'
  · have h' : inl a = outer (i + 1) := h
    rw [houter] at h'
    exact Sum.inl_ne_inr h'

theorem glued_not_isOuterEdge_right (houter : ∀ i, outer i = inr (o i)) (x : V ⊕ W) (a : V) :
    ¬ (glued G H att outer hinj hadj).IsOuterEdge x (inl a) := by
  rintro ⟨i, ⟨-, h⟩ | ⟨h, -⟩⟩
  · have h' : inl a = outer (i + 1) := h
    rw [houter] at h'
    exact Sum.inl_ne_inr h'
  · have h' : inl a = outer i := h
    rw [houter] at h'
    exact Sum.inl_ne_inr h'

/-! #### Links -/

/-- Every neighbour of a vertex `x` of the base is joined, inside the link of `x`, to a
neighbour of `x` in the base. -/
theorem glued_link_anchor (hG : IsBase G b d) (hH : ∀ n m, H.Adj n m ↔ adj n m = true)
    (hatt : ∀ n a, att n a ↔ ∃ j, t n j = true ∧ a = b j) (hg : GoodGadget adj t o d N)
    (x : V) (y : V ⊕ W) (hy : (glue G H att).Adj (inl x) y) :
    ∃ a, G.Adj x a ∧
      Relation.ReflTransGen ((glued G H att outer hinj hadj).LinkAdj (inl x)) y (inl a) := by
  rcases y with a | n
  · exact ⟨a, hy, Relation.ReflTransGen.refl⟩
  · have hn : att n x := hy
    obtain ⟨i, hi, rfl⟩ := (hatt n x).1 hn
    obtain ⟨m, ⟨j, hj, hij⟩, hmi, hreach⟩ := hg.base_link i n hi
    have hadj' : G.Adj (b i) (b j) := by
      rcases hij with rfl | rfl
      · exact hG.adj i
      · exact (hG.adj j).symm
    have r1 : Relation.ReflTransGen ((glued G H att outer hinj hadj).LinkAdj (inl (b i)))
        (inr m) (inr n) := by
      refine rtg_map inr (fun p q hpq => ?_) (rtg_of_reach hreach)
      simp only [Bool.and_eq_true] at hpq
      exact ⟨(hH p q).2 hpq.1.1, (att_boundary hG.inj hatt p i).2 hpq.1.2,
        (att_boundary hG.inj hatt q i).2 hpq.2⟩
    have r2 : (glued G H att outer hinj hadj).LinkAdj (inl (b i)) (inr m) (inl (b j)) :=
      ⟨(att_boundary hG.inj hatt m j).2 hj, (att_boundary hG.inj hatt m i).2 hmi, hadj'⟩
    exact ⟨b j, hadj', (rtg_symm (fun _ _ => linkAdj_symm) r1).tail r2⟩

theorem glued_link_connected_inl (hG : IsBase G b d) (hH : ∀ n m, H.Adj n m ↔ adj n m = true)
    (hatt : ∀ n a, att n a ↔ ∃ j, t n j = true ∧ a = b j) (hg : GoodGadget adj t o d N)
    (x : V) (y₁ y₂ : V ⊕ W) (h₁ : (glue G H att).Adj (inl x) y₁)
    (h₂ : (glue G H att).Adj (inl x) y₂) :
    Relation.ReflTransGen ((glued G H att outer hinj hadj).LinkAdj (inl x)) y₁ y₂ := by
  obtain ⟨a₁, ha₁, r₁⟩ := glued_link_anchor outer hinj hadj hG hH hatt hg x y₁ h₁
  obtain ⟨a₂, ha₂, r₂⟩ := glued_link_anchor outer hinj hadj hG hH hatt hg x y₂ h₂
  have mid : Relation.ReflTransGen ((glued G H att outer hinj hadj).LinkAdj (inl x))
      (inl a₁) (inl a₂) :=
    rtg_map inl (fun p q hpq =>
        (⟨hpq.1, hpq.2.1, hpq.2.2⟩ : (glued G H att outer hinj hadj).LinkAdj (inl x) (inl p) (inl q)))
      (hG.link_connected x a₁ a₂ ha₁ ha₂)
  exact (r₁.trans mid).trans (rtg_symm (fun _ _ => linkAdj_symm) r₂)

/-- The link relation `linkB` of a gadget vertex is realised in the glued graph. -/
theorem glued_linkAdj_of_linkB (hG : IsBase G b d) (hH : ∀ n m, H.Adj n m ↔ adj n m = true)
    (hatt : ∀ n a, att n a ↔ ∃ j, t n j = true ∧ a = b j) (n : W) (y y' : Fin k ⊕ W)
    (h : linkB adj t n y y' = true) :
    (glued G H att outer hinj hadj).LinkAdj (inr n) (Sum.map b id y) (Sum.map b id y') := by
  rcases y with i | m <;> rcases y' with j | l
  · simp only [linkB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hij, hi⟩, hj⟩ := h
    refine ⟨?_, (att_boundary hG.inj hatt n i).2 hi, (att_boundary hG.inj hatt n j).2 hj⟩
    rcases hij with rfl | rfl
    · exact hG.adj i
    · exact (hG.adj j).symm
  · simp only [linkB, Bool.and_eq_true] at h
    obtain ⟨⟨hli, hi⟩, hnl⟩ := h
    exact ⟨(att_boundary hG.inj hatt l i).2 hli, (att_boundary hG.inj hatt n i).2 hi,
      (hH n l).2 hnl⟩
  · simp only [linkB, Bool.and_eq_true] at h
    obtain ⟨⟨hmj, hnm⟩, hj⟩ := h
    exact ⟨(att_boundary hG.inj hatt m j).2 hmj, (hH n m).2 hnm,
      (att_boundary hG.inj hatt n j).2 hj⟩
  · simp only [linkB, Bool.and_eq_true] at h
    obtain ⟨⟨hml, hnm⟩, hnl⟩ := h
    exact ⟨(hH m l).2 hml, (hH n m).2 hnm, (hH n l).2 hnl⟩

theorem glued_nbr_exists (hH : ∀ n m, H.Adj n m ↔ adj n m = true)
    (hatt : ∀ n a, att n a ↔ ∃ j, t n j = true ∧ a = b j) (n : W) (z : V ⊕ W)
    (hz : (glue G H att).Adj (inr n) z) :
    ∃ y, nbrB adj t n y = true ∧ z = Sum.map b id y := by
  rcases z with a | m
  · obtain ⟨j, hj, rfl⟩ := (hatt n a).1 hz
    exact ⟨inl j, hj, rfl⟩
  · exact ⟨inr m, (hH n m).1 hz, rfl⟩

theorem glued_link_connected_inr (hG : IsBase G b d) (hH : ∀ n m, H.Adj n m ↔ adj n m = true)
    (hatt : ∀ n a, att n a ↔ ∃ j, t n j = true ∧ a = b j) (hg : GoodGadget adj t o d N)
    (n : W) (z₁ z₂ : V ⊕ W) (h₁ : (glue G H att).Adj (inr n) z₁)
    (h₂ : (glue G H att).Adj (inr n) z₂) :
    Relation.ReflTransGen ((glued G H att outer hinj hadj).LinkAdj (inr n)) z₁ z₂ := by
  obtain ⟨y₁, hy₁, rfl⟩ := glued_nbr_exists hH hatt n z₁ h₁
  obtain ⟨y₂, hy₂, rfl⟩ := glued_nbr_exists hH hatt n z₂ h₂
  exact rtg_map (Sum.map b id)
    (fun p q hpq => glued_linkAdj_of_linkB outer hinj hadj hG hH hatt n p q hpq)
    (rtg_of_reach (hg.new_link n y₁ y₂ hy₁ hy₂))

/-! #### Connectedness -/

theorem glue_connected (hG : IsBase G b d) (hH : ∀ n m, H.Adj n m ↔ adj n m = true)
    (hatt : ∀ n a, att n a ↔ ∃ j, t n j = true ∧ a = b j) (hg : GoodGadget adj t o d N) :
    (glue G H att).Connected := by
  have : Nonempty (V ⊕ W) := ⟨inl (b 0)⟩
  let f : G →g glue G H att := ⟨inl, fun hab => hab⟩
  have key : ∀ y, (glue G H att).Reachable (inl (b 0)) y := by
    rintro (a | n)
    · exact (hG.connected.preconnected (b 0) a).map f
    · obtain ⟨m, ⟨j, hj⟩, hreach⟩ := hg.conn n
      have r1 : (glue G H att).Reachable (inl (b 0)) (inr m) :=
        ((hG.connected.preconnected (b 0) (b j)).map f).trans
          (SimpleGraph.Adj.reachable
            (show (glue G H att).Adj (inl (b j)) (inr m) from
              (att_boundary hG.inj hatt m j).2 hj))
      have r2 : Relation.ReflTransGen (glue G H att).Adj (inr m) (inr n) :=
        rtg_map inr (fun p q hpq => (hH p q).2 hpq) (rtg_of_reach hreach)
      exact r1.trans ((SimpleGraph.reachable_iff_reflTransGen _ _).2 r2)
  exact ⟨fun u v => (key u).symm.trans (key v)⟩

/-! #### The main statement -/

/-- **Gluing a good gadget onto a base gives a 4-candidate.** -/
theorem glued_isCandidate (hG : IsBase G b d) (hg : GoodGadget adj t o d N)
    (hH : ∀ n m, H.Adj n m ↔ adj n m = true)
    (hatt : ∀ n a, att n a ↔ ∃ j, t n j = true ∧ a = b j)
    (houter : ∀ i, outer i = inr (o i)) :
    (glued G H att outer hinj hadj).IsCandidate where
  connected := glue_connected hG hH hatt hg
  euler := by
    have h1 := (glue G H att).sum_degrees_eq_twice_card_edges
    have h2 := G.sum_degrees_eq_twice_card_edges
    have h3 := glue_sum_degree (G := G) hG.inj hH hatt
    have h4 := hG.euler
    have h5 := hg.euler
    have h6 : Fintype.card (V ⊕ W) = Fintype.card V + Fintype.card W := Fintype.card_sum
    show (glue G H att).edgeFinset.card + 7 = 3 * Fintype.card (V ⊕ W)
    omega
  edge_inner := by
    rintro (a | n) (c | m) hadj' hno
    · rw [glued_commonCount_inl_inl, card_att_pair hG.inj hG.induced hatt hg.base_edge hadj']
      by_cases ho : ∃ i, (a = b i ∧ c = b (i + 1)) ∨ (c = b i ∧ a = b (i + 1))
      · rw [hG.edge_outer a c hadj' ho, ite_eq_left ho]
      · rw [hG.edge_inner a c hadj' ho, ite_eq_right ho]
    · exact glued_commonCount_cross outer hinj hadj hG hH hatt hg hadj'
    · rw [commonCount_comm]
      exact glued_commonCount_cross outer hinj hadj hG hH hatt hg hadj'
    · rw [glued_commonCount_new outer hinj hadj hG hH hatt,
        hg.new_edge n m ((hH n m).1 hadj'), ite_eq_right]
      exact fun h => hno ((glued_isOuterEdge_inr outer hinj hadj houter n m).2 h)
  edge_outer := by
    rintro (a | n) (c | m) hadj' ho
    · exact absurd ho (glued_not_isOuterEdge_left outer hinj hadj houter a _)
    · exact absurd ho (glued_not_isOuterEdge_left outer hinj hadj houter a _)
    · exact absurd ho (glued_not_isOuterEdge_right outer hinj hadj houter _ c)
    · rw [glued_commonCount_new outer hinj hadj hG hH hatt,
        hg.new_edge n m ((hH n m).1 hadj'), ite_eq_left]
      exact (glued_isOuterEdge_inr outer hinj hadj houter n m).1 ho
  link_connected := by
    rintro (x | n) y₁ y₂ h₁ h₂
    · exact glued_link_connected_inl outer hinj hadj hG hH hatt hg x y₁ y₂ h₁ h₂
    · exact glued_link_connected_inr outer hinj hadj hG hH hatt hg n y₁ y₂ h₁ h₂
  internal_degree := by
    rintro (a | n) hv
    · show 5 ≤ (glue G H att).degree (inl a)
      rw [glue_degree_inl]
      by_cases ha : a ∈ Set.range b
      · obtain ⟨i, rfl⟩ := ha
        have h1 := hG.boundary_degree i
        have h2 := hg.base_degree i
        have h3 : (univ.filter fun n => att n (b i)).card
            = (univ.filter fun n => t n i = true).card :=
          card_filter_congr' fun n => att_boundary hG.inj hatt n i
        omega
      · have := hG.internal_degree a ha
        omega
    · show 5 ≤ (glue G H att).degree (inr n)
      rw [glue_degree_inr, card_att hG.inj hatt, degree_eq_adj hH]
      refine hg.new_degree n fun i hi => hv ⟨i, ?_⟩
      show outer i = inr n
      rw [houter, hi]

end Glue

end Conjecture30
