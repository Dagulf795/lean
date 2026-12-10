import Conjecture30.CoreTheorem

/-!
# The fingerprint of the annulus

The outer vertices of an annulus gluing `opD F` have degrees `4, 5, 4, 4`.  This file proves that
the converse holds, at every order and without any enumeration:

* `isCandidate_of_opD_isCandidate`, `opD_isCandidate_iff` : **the converse of Lemma 14**.  The
  annulus glued onto `F` is a 4-candidate *if and only if* `F` is a 5-candidate whose outer cycle
  `v₁…v₅` is induced and in which `v₃` has degree at least four.
* `MarkedGraph.IsDisk.exists_opD_iso` : a triangulated disc whose boundary 4-cycle has vertices of
  degrees `4, 5, 4, 4` is the annulus glued onto the graph induced on its internal vertices.
* `exists_opD_of_signature`, `candidate_signature_iff` : a marked graph is a 4-candidate with
  outer degrees `{4, 4, 4, 5}` if and only if it is the annulus glued onto a 5-candidate with
  induced outer cycle in which `v₃` has degree at least four.
* `signature_iff_core` : a marked graph is a bichromatic-forbidding 4-candidate with outer degrees
  `{4, 4, 4, 5}` if and only if it is the annulus glued onto a core.
* `G_succ_not_iso_opD` : the hypothesis on the degrees cannot be dropped; the counterexamples on
  `23, 27, …` vertices of the infinite family are not annulus gluings.

The second statement is the "fingerprint" of the annulus: the two inner neighbours of each corner
of degree four and the three inner neighbours of the corner of degree five form a pentagon, joined
to the outer 4-cycle exactly as in the annulus.
-/

open Finset Sum

namespace Conjecture30

open MarkedGraph

set_option linter.unusedSectionVars false

/-! ### Generalities -/

section General

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem degree_le_of_nbr_mem {v : V} (s : Finset V) (hs : ∀ y, G.Adj v y → y ∈ s) :
    G.degree v ≤ s.card := by
  rw [degree_eq_card_filter]
  exact card_le_card fun y hy => hs y (mem_filter.1 hy).2

/-- If `v` has at most `|s|` neighbours and every element of `s` is one, then every neighbour of
`v` is in `s`. -/
theorem nbr_mem_of_degree_le {v : V} (s : Finset V) (hs : ∀ y ∈ s, G.Adj v y)
    (hdeg : G.degree v ≤ s.card) {y : V} (hy : G.Adj v y) : y ∈ s := by
  rw [degree_eq_card_filter] at hdeg
  have hsub : s ⊆ univ.filter fun w => G.Adj v w :=
    fun z hz => mem_filter.2 ⟨mem_univ _, hs z hz⟩
  rw [eq_of_subset_of_card_le hsub hdeg]
  exact mem_filter.2 ⟨mem_univ _, hy⟩

theorem exists_nbr_notMem {v : V} (s : Finset V) (hdeg : s.card < G.degree v) :
    ∃ y, G.Adj v y ∧ y ∉ s := by
  rw [degree_eq_card_filter] at hdeg
  obtain ⟨y, hy, hys⟩ := exists_mem_notMem_of_card_lt_card hdeg
  exact ⟨y, (mem_filter.1 hy).2, hys⟩

theorem card_four {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Finset V).card = 4 := by
  rw [card_insert_of_notMem (by simp [hab, hac, had]),
    card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]

end General

/-- A relation-preserving map up to chains. -/
theorem rtg_lift {α β : Type*} {r : α → α → Prop} {p : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → Relation.ReflTransGen p (f a) (f b)) {a b : α}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen p (f a) (f b) := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.trans (h _ _ hbc)

/-- **Parity.**  In a finite graph, a vertex `u` of odd degree is joined by a path to the only
other vertex `u'` that may have odd degree. -/
theorem rtg_of_odd_degree {V : Type*} [Fintype V] (L : SimpleGraph V) [DecidableRel L.Adj]
    {u u' : V} (hu : Odd (L.degree u)) (heven : ∀ x, x ≠ u → x ≠ u' → Even (L.degree x)) :
    Relation.ReflTransGen L.Adj u u' := by
  classical
  by_contra hnot
  -- the part of `L` inside the component of `u`
  let K : V → Prop := fun x => Relation.ReflTransGen L.Adj u x
  let LK : SimpleGraph V :=
    { Adj := fun x y => L.Adj x y ∧ K x
      symm := ⟨fun x y h => ⟨L.symm.symm _ _ h.1, Relation.ReflTransGen.tail h.2 h.1⟩⟩
      loopless := ⟨fun x h => L.irrefl h.1⟩ }
  have hdeg : ∀ x, K x → LK.degree x = L.degree x := by
    intro x hx
    rw [degree_eq_card_filter, degree_eq_card_filter]
    exact card_filter_congr' fun y => ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  have hdeg0 : ∀ x, ¬ K x → LK.degree x = 0 := by
    intro x hx
    rw [degree_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
    exact fun y _ h => hx h.2
  have hKu : K u := Relation.ReflTransGen.refl
  obtain ⟨w, hwu, hw⟩ :=
    LK.exists_ne_odd_degree_of_exists_odd_degree u (by rw [hdeg u hKu]; exact hu)
  by_cases hKw : K w
  · rw [hdeg w hKw] at hw
    have hwu' : w ≠ u' := fun e => hnot (e ▸ hKw)
    exact (Nat.not_even_iff_odd.2 hw) (heven w hwu hwu')
  · rw [hdeg0 w hKw] at hw
    exact absurd hw (by decide)

/-! ### Triangulated discs: common neighbours and links -/

namespace MarkedGraph

variable {C : MarkedGraph}

theorem isOuterEdge_succ (C : MarkedGraph) (i : Fin 4) :
    C.IsOuterEdge (C.outer i) (C.outer (i + 1)) := ⟨i, Or.inl ⟨rfl, rfl⟩⟩

theorem isOuterEdge_succ' (C : MarkedGraph) (i : Fin 4) :
    C.IsOuterEdge (C.outer (i + 1)) (C.outer i) := ⟨i, Or.inr ⟨rfl, rfl⟩⟩

theorem not_isOuterEdge_of_ne {a p : C.V} (hp : ∀ j, p ≠ C.outer j) : ¬ C.IsOuterEdge a p := by
  rintro ⟨i, ⟨-, h⟩ | ⟨h, -⟩⟩
  · exact hp _ h
  · exact hp _ h

/-- Two adjacent vertices of an induced marked cycle are consecutive. -/
theorem OuterInduced.eq_of_adj (hind : C.OuterInduced) {i j : Fin 4}
    (hij : C.G.Adj (C.outer i) (C.outer j)) : j = i + 1 ∨ i = j + 1 := by
  rcases fin4_pair i j with h | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact absurd hij C.G.irrefl
  · exact absurd hij hind.1
  · exact absurd hij.symm hind.1
  · exact absurd hij hind.2
  · exact absurd hij.symm hind.2

theorem fin4_apex : ∀ i j : Fin 4, (j = i + 1 ∨ i = j + 1) → (j = i + 1 + 1 ∨ i + 1 = j + 1) →
    False := by decide

/-- The third vertex of the triangle on an edge of an induced marked cycle is not on the cycle. -/
theorem OuterInduced.apex_ne_outer (hind : C.OuterInduced) {i : Fin 4} {p : C.V}
    (hp : C.G.Adj (C.outer i) p ∧ C.G.Adj (C.outer (i + 1)) p) (j : Fin 4) : p ≠ C.outer j := by
  rintro rfl
  exact fin4_apex i j (hind.eq_of_adj hp.1) (hind.eq_of_adj hp.2)

namespace IsDisk

/-- An edge of the marked cycle lies in one triangle only. -/
theorem common_unique (h : C.IsDisk) {a b p q : C.V} (hab : C.G.Adj a b) (ho : C.IsOuterEdge a b)
    (hp : C.G.Adj a p ∧ C.G.Adj b p) (hq : C.G.Adj a q ∧ C.G.Adj b q) : p = q := by
  have h1 : (univ.filter fun x => C.G.Adj a x ∧ C.G.Adj b x).card = 1 := h.edge_outer a b hab ho
  obtain ⟨z, hz⟩ := card_eq_one.1 h1
  have hp' : p ∈ univ.filter fun x => C.G.Adj a x ∧ C.G.Adj b x := mem_filter.2 ⟨mem_univ _, hp⟩
  have hq' : q ∈ univ.filter fun x => C.G.Adj a x ∧ C.G.Adj b x := mem_filter.2 ⟨mem_univ _, hq⟩
  rw [hz, mem_singleton] at hp' hq'
  rw [hp', hq']

/-- Every edge of the marked cycle lies in a triangle. -/
theorem exists_apex (h : C.IsDisk) (i : Fin 4) :
    ∃ p, C.G.Adj (C.outer i) p ∧ C.G.Adj (C.outer (i + 1)) p := by
  have h1 : (univ.filter fun x => C.G.Adj (C.outer i) x ∧ C.G.Adj (C.outer (i + 1)) x).card = 1 :=
    h.edge_outer _ _ (C.outer_adj i) (C.isOuterEdge_succ i)
  obtain ⟨z, hz⟩ := card_eq_one.1 h1
  have hz' : z ∈ univ.filter fun x => C.G.Adj (C.outer i) x ∧ C.G.Adj (C.outer (i + 1)) x := by
    rw [hz]
    exact mem_singleton_self z
  exact ⟨z, (mem_filter.1 hz').2⟩

/-- An edge off the marked cycle lies in two triangles only. -/
theorem common_eq (h : C.IsDisk) {a b p q y : C.V} (hab : C.G.Adj a b)
    (hno : ¬ C.IsOuterEdge a b) (hpq : p ≠ q) (hp : C.G.Adj a p ∧ C.G.Adj b p)
    (hq : C.G.Adj a q ∧ C.G.Adj b q) (hy : C.G.Adj a y ∧ C.G.Adj b y) : y = p ∨ y = q := by
  have h2 : (univ.filter fun x => C.G.Adj a x ∧ C.G.Adj b x).card = 2 := h.edge_inner a b hab hno
  have hsub : ({p, q} : Finset C.V) ⊆ univ.filter fun x => C.G.Adj a x ∧ C.G.Adj b x := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact mem_filter.2 ⟨mem_univ _, hp⟩
    · rw [mem_singleton.1 hz]
      exact mem_filter.2 ⟨mem_univ _, hq⟩
  have heq := eq_of_subset_of_card_le hsub (by rw [h2, card_pair hpq])
  have hy' : y ∈ univ.filter fun x => C.G.Adj a x ∧ C.G.Adj b x :=
    mem_filter.2 ⟨mem_univ _, hy⟩
  rw [← heq, mem_insert, mem_singleton] at hy'
  exact hy'

/-- An edge off the marked cycle lies in a triangle that avoids a given vertex. -/
theorem exists_common_ne (h : C.IsDisk) {a b : C.V} (hab : C.G.Adj a b)
    (hno : ¬ C.IsOuterEdge a b) (p : C.V) : ∃ y, y ≠ p ∧ C.G.Adj a y ∧ C.G.Adj b y := by
  have h2 : (univ.filter fun x => C.G.Adj a x ∧ C.G.Adj b x).card = 2 := h.edge_inner a b hab hno
  obtain ⟨y, hy, hyp⟩ := exists_mem_notMem_of_card_lt_card
    (s := ({p} : Finset C.V)) (t := univ.filter fun x => C.G.Adj a x ∧ C.G.Adj b x)
    (by rw [card_singleton, h2]; norm_num)
  exact ⟨y, fun e => hyp (mem_singleton.2 e), (mem_filter.1 hy).2⟩

/-- A set of vertices that contains a neighbour of `v` and is closed under adjacency inside the
link of `v` contains every neighbour of `v`: the link is connected. -/
theorem mem_of_closed (h : C.IsDisk) {v x : C.V} (s : Finset C.V) (hx : C.G.Adj v x)
    (hxs : x ∈ s)
    (hclosed : ∀ z w, z ∈ s → C.G.Adj v z → C.G.Adj v w → C.G.Adj z w → w ∈ s) {y : C.V}
    (hy : C.G.Adj v y) : y ∈ s := by
  have key : ∀ y, Relation.ReflTransGen (C.LinkAdj v) x y → y ∈ s := by
    intro y hr
    induction hr with
    | refl => exact hxs
    | tail _ hbc ih => exact hclosed _ _ ih hbc.2.1 hbc.2.2 hbc.1
  exact key y (h.link_connected v x y hx hy)

theorem degree_le_of_closed (h : C.IsDisk) {v x : C.V} (s : Finset C.V) (hx : C.G.Adj v x)
    (hxs : x ∈ s)
    (hclosed : ∀ z w, z ∈ s → C.G.Adj v z → C.G.Adj v w → C.G.Adj z w → w ∈ s) :
    C.G.degree v ≤ s.card :=
  degree_le_of_nbr_mem s fun _ hy => h.mem_of_closed s hx hxs hclosed hy

/-- If the link of a vertex `v` that is on no edge of the marked cycle contains a 4-cycle, then
`v` has degree at most four: the link is that cycle. -/
theorem degree_le_four_of_link_cycle (h : C.IsDisk) {v x₁ x₂ x₃ x₄ : C.V}
    (hno : ∀ y, ¬ C.IsOuterEdge v y)
    (h₁ : C.G.Adj v x₁) (h₂ : C.G.Adj v x₂) (h₃ : C.G.Adj v x₃) (h₄ : C.G.Adj v x₄)
    (h₁₂ : C.G.Adj x₁ x₂) (h₂₃ : C.G.Adj x₂ x₃) (h₃₄ : C.G.Adj x₃ x₄) (h₄₁ : C.G.Adj x₄ x₁)
    (n₁₃ : x₁ ≠ x₃) (n₂₄ : x₂ ≠ x₄) : C.G.degree v ≤ 4 := by
  refine (h.degree_le_of_closed {x₁, x₂, x₃, x₄} h₁ (by simp) ?_).trans card_le_four
  intro z w hz hvz hvw hzw
  simp only [mem_insert, mem_singleton] at hz ⊢
  rcases hz with hz | hz | hz | hz
  · rw [hz] at hzw
    rcases h.common_eq h₁ (hno _) n₂₄ ⟨h₂, h₁₂⟩ ⟨h₄, h₄₁.symm⟩ ⟨hvw, hzw⟩ with e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inr e))
  · rw [hz] at hzw
    rcases h.common_eq h₂ (hno _) n₁₃ ⟨h₁, h₁₂.symm⟩ ⟨h₃, h₂₃⟩ ⟨hvw, hzw⟩ with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl e))
  · rw [hz] at hzw
    rcases h.common_eq h₃ (hno _) n₂₄ ⟨h₂, h₂₃.symm⟩ ⟨h₄, h₃₄⟩ ⟨hvw, hzw⟩ with e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inr e))
  · rw [hz] at hzw
    rcases h.common_eq h₄ (hno _) n₁₃ ⟨h₁, h₄₁⟩ ⟨h₃, h₃₄.symm⟩ ⟨hvw, hzw⟩ with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl e))

/-- If the link of a vertex `v` that is on no edge of the marked cycle contains a triangle, then
`v` has degree at most three. -/
theorem degree_le_three_of_link_triangle (h : C.IsDisk) {v x₁ x₂ x₃ : C.V}
    (hno : ∀ y, ¬ C.IsOuterEdge v y)
    (h₁ : C.G.Adj v x₁) (h₂ : C.G.Adj v x₂) (h₃ : C.G.Adj v x₃)
    (h₁₂ : C.G.Adj x₁ x₂) (h₂₃ : C.G.Adj x₂ x₃) (h₃₁ : C.G.Adj x₃ x₁) : C.G.degree v ≤ 3 := by
  refine (h.degree_le_of_closed {x₁, x₂, x₃} h₁ (by simp) ?_).trans card_le_three
  intro z w hz hvz hvw hzw
  simp only [mem_insert, mem_singleton] at hz ⊢
  rcases hz with hz | hz | hz
  · rw [hz] at hzw
    rcases h.common_eq h₁ (hno _) (C.G.ne_of_adj h₂₃) ⟨h₂, h₁₂⟩ ⟨h₃, h₃₁.symm⟩ ⟨hvw, hzw⟩
      with e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  · rw [hz] at hzw
    rcases h.common_eq h₂ (hno _) (C.G.ne_of_adj h₃₁).symm ⟨h₁, h₁₂.symm⟩ ⟨h₃, h₂₃⟩ ⟨hvw, hzw⟩
      with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr e)
  · rw [hz] at hzw
    rcases h.common_eq h₃ (hno _) (C.G.ne_of_adj h₁₂) ⟨h₁, h₃₁⟩ ⟨h₂, h₂₃.symm⟩ ⟨hvw, hzw⟩
      with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)

/-! ### The corners of a disc -/

/-- If two consecutive vertices of the marked cycle have degree at least three, the marked cycle
is induced: a chord would cut off a corner of degree two. -/
theorem outerInduced_of_degree (h : C.IsDisk) (h1 : 3 ≤ C.outerDeg 1) (h2 : 3 ≤ C.outerDeg 2) :
    C.OuterInduced := by
  constructor
  · intro hch
    have hle : C.G.degree (C.outer 1) ≤ 2 := by
      refine (h.degree_le_of_closed {C.outer 0, C.outer 2} (C.outer_adj' 0) (by simp) ?_).trans
        card_le_two
      intro z w hz hvz hvw hzw
      simp only [mem_insert, mem_singleton] at hz ⊢
      rcases hz with hz | hz
      · rw [hz] at hzw
        exact Or.inr (h.common_unique (C.outer_adj' 0) (C.isOuterEdge_succ' 0) ⟨hvw, hzw⟩
          ⟨C.outer_adj 1, hch⟩)
      · rw [hz] at hzw
        exact Or.inl (h.common_unique (C.outer_adj 1) (C.isOuterEdge_succ 1) ⟨hvw, hzw⟩
          ⟨C.outer_adj' 0, hch.symm⟩)
    unfold outerDeg at h1
    omega
  · intro hch
    have hle : C.G.degree (C.outer 2) ≤ 2 := by
      refine (h.degree_le_of_closed {C.outer 1, C.outer 3} (C.outer_adj' 1) (by simp) ?_).trans
        card_le_two
      intro z w hz hvz hvw hzw
      simp only [mem_insert, mem_singleton] at hz ⊢
      rcases hz with hz | hz
      · rw [hz] at hzw
        exact Or.inr (h.common_unique (C.outer_adj' 1) (C.isOuterEdge_succ' 1) ⟨hvw, hzw⟩
          ⟨C.outer_adj 2, hch⟩)
      · rw [hz] at hzw
        exact Or.inl (h.common_unique (C.outer_adj 2) (C.isOuterEdge_succ 2) ⟨hvw, hzw⟩
          ⟨C.outer_adj' 1, hch.symm⟩)
    unfold outerDeg at h2
    omega

/-- The triangles on two consecutive edges of the marked cycle have different third vertices, if
the common end of the two edges has degree at least four. -/
theorem apex_ne (h : C.IsDisk) (hind : C.OuterInduced) {i : Fin 4} {p q : C.V}
    (hp : C.G.Adj (C.outer i) p ∧ C.G.Adj (C.outer (i + 1)) p)
    (hq : C.G.Adj (C.outer (i + 1)) q ∧ C.G.Adj (C.outer (i + 1 + 1)) q)
    (hdeg : 4 ≤ C.outerDeg (i + 1)) : p ≠ q := by
  intro hpq
  rw [← hpq] at hq
  have hpo := hind.apex_ne_outer hp
  have hle : C.G.degree (C.outer (i + 1)) ≤ 3 := by
    refine (h.degree_le_of_closed {C.outer i, p, C.outer (i + 1 + 1)} (C.outer_adj' i) (by simp)
      ?_).trans card_le_three
    intro z w hz hvz hvw hzw
    simp only [mem_insert, mem_singleton] at hz ⊢
    rcases hz with hz | hz | hz
    · rw [hz] at hzw
      exact Or.inr (Or.inl (h.common_unique (C.outer_adj' i) (C.isOuterEdge_succ' i) ⟨hvw, hzw⟩
        ⟨hp.2, hp.1⟩))
    · rw [hz] at hzw
      rcases h.common_eq hp.2 (not_isOuterEdge_of_ne hpo) (C.outer_ne (fin4_ne_succ_succ i))
        ⟨C.outer_adj' i, hp.1.symm⟩ ⟨C.outer_adj (i + 1), hq.2.symm⟩ ⟨hvw, hzw⟩ with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr e)
    · rw [hz] at hzw
      exact Or.inr (Or.inl (h.common_unique (C.outer_adj (i + 1)) (C.isOuterEdge_succ (i + 1))
        ⟨hvw, hzw⟩ hq))
  unfold outerDeg at hdeg
  omega

/-- The triangles on two opposite edges of the marked cycle have different third vertices. -/
theorem apex_ne_opposite (h : C.IsDisk) (hind : C.OuterInduced) {i : Fin 4} {p q : C.V}
    (hp : C.G.Adj (C.outer i) p ∧ C.G.Adj (C.outer (i + 1)) p)
    (hq : C.G.Adj (C.outer (i + 1 + 1)) q ∧ C.G.Adj (C.outer (i + 1 + 1 + 1)) q)
    (hdeg : 4 ≤ C.outerDeg (i + 1)) : p ≠ q := by
  intro hpq
  rw [← hpq] at hq
  exact h.apex_ne hind hp ⟨hp.2, hq.1⟩ hdeg rfl

/-- **A corner of degree four.**  Let `p` and `q` be the third vertices of the triangles on the
two edges of the marked cycle at `outer (i + 1)`.  If that vertex has degree four, then its
neighbours are its two neighbours on the cycle, `p` and `q`, and `p` is adjacent to `q`. -/
theorem corner_four (h : C.IsDisk) (hind : C.OuterInduced) {i : Fin 4} {p q : C.V}
    (hp : C.G.Adj (C.outer i) p ∧ C.G.Adj (C.outer (i + 1)) p)
    (hq : C.G.Adj (C.outer (i + 1)) q ∧ C.G.Adj (C.outer (i + 1 + 1)) q)
    (hdeg : C.outerDeg (i + 1) = 4) :
    C.G.Adj p q ∧ ∀ y, C.G.Adj (C.outer (i + 1)) y →
      y = C.outer i ∨ y = C.outer (i + 1 + 1) ∨ y = p ∨ y = q := by
  have hpo := hind.apex_ne_outer hp
  have hqo := hind.apex_ne_outer hq
  have hpq : p ≠ q := h.apex_ne hind hp hq (by rw [hdeg])
  have hcard : ({C.outer i, C.outer (i + 1 + 1), p, q} : Finset C.V).card = 4 :=
    card_four (C.outer_ne (fin4_ne_succ_succ i)) (hpo i).symm (hqo i).symm (hpo _).symm
      (hqo _).symm hpq
  have hnbr : ∀ y, C.G.Adj (C.outer (i + 1)) y →
      y = C.outer i ∨ y = C.outer (i + 1 + 1) ∨ y = p ∨ y = q := by
    intro y hy
    have hmem : y ∈ ({C.outer i, C.outer (i + 1 + 1), p, q} : Finset C.V) := by
      refine nbr_mem_of_degree_le _ ?_ (by rw [hcard]; exact hdeg.le) hy
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with hz | hz | hz | hz <;> rw [hz]
      · exact C.outer_adj' i
      · exact C.outer_adj (i + 1)
      · exact hp.2
      · exact hq.1
    simpa only [mem_insert, mem_singleton] using hmem
  refine ⟨?_, hnbr⟩
  obtain ⟨y, hy, hvy, hpy⟩ := h.exists_common_ne hp.2 (not_isOuterEdge_of_ne hpo) (C.outer i)
  rcases hnbr y hvy with e | e | e | e
  · exact absurd e hy
  · rw [e] at hpy
    exact absurd (h.common_unique (C.outer_adj (i + 1)) (C.isOuterEdge_succ (i + 1)) ⟨hp.2, hpy.symm⟩
      hq) hpq
  · rw [e] at hpy
    exact absurd hpy C.G.irrefl
  · rw [e] at hpy
    exact hpy

/-- **A corner of degree five.**  With `p` and `q` as in `corner_four`: if `outer (i + 1)` has
degree five, then it has exactly one further neighbour `x`, which is not on the marked cycle and
is adjacent to `p` and to `q`. -/
theorem corner_five (h : C.IsDisk) (hind : C.OuterInduced) {i : Fin 4} {p q : C.V}
    (hp : C.G.Adj (C.outer i) p ∧ C.G.Adj (C.outer (i + 1)) p)
    (hq : C.G.Adj (C.outer (i + 1)) q ∧ C.G.Adj (C.outer (i + 1 + 1)) q)
    (hdeg : C.outerDeg (i + 1) = 5) :
    ∃ x, (∀ j, x ≠ C.outer j) ∧ x ≠ p ∧ x ≠ q ∧ C.G.Adj (C.outer (i + 1)) x ∧ C.G.Adj p x ∧
      C.G.Adj q x ∧ ¬ C.G.Adj (C.outer i) x ∧ ¬ C.G.Adj (C.outer (i + 1 + 1)) x ∧
      ∀ y, C.G.Adj (C.outer (i + 1)) y →
        y = x ∨ y = C.outer i ∨ y = C.outer (i + 1 + 1) ∨ y = p ∨ y = q := by
  have hpo := hind.apex_ne_outer hp
  have hqo := hind.apex_ne_outer hq
  have hpq : p ≠ q := h.apex_ne hind hp hq (by rw [hdeg]; norm_num)
  have hcard : ({C.outer i, C.outer (i + 1 + 1), p, q} : Finset C.V).card = 4 :=
    card_four (C.outer_ne (fin4_ne_succ_succ i)) (hpo i).symm (hqo i).symm (hpo _).symm
      (hqo _).symm hpq
  have hdeg' : C.G.degree (C.outer (i + 1)) = 5 := hdeg
  obtain ⟨x, hvx, hx⟩ := exists_nbr_notMem (G := C.G) (v := C.outer (i + 1))
    {C.outer i, C.outer (i + 1 + 1), p, q} (by rw [hcard, hdeg']; norm_num)
  have hx' := hx
  simp only [mem_insert, mem_singleton, not_or] at hx'
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx'
  have hcard5 : (insert x ({C.outer i, C.outer (i + 1 + 1), p, q} : Finset C.V)).card = 5 := by
    rw [card_insert_of_notMem hx, hcard]
  have hnbr : ∀ y, C.G.Adj (C.outer (i + 1)) y →
      y = x ∨ y = C.outer i ∨ y = C.outer (i + 1 + 1) ∨ y = p ∨ y = q := by
    intro y hy
    have hmem : y ∈ insert x ({C.outer i, C.outer (i + 1 + 1), p, q} : Finset C.V) := by
      refine nbr_mem_of_degree_le _ ?_ (by rw [hcard5]; exact hdeg.le) hy
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with hz | hz | hz | hz | hz <;> rw [hz]
      · exact hvx
      · exact C.outer_adj' i
      · exact C.outer_adj (i + 1)
      · exact hp.2
      · exact hq.1
    simpa only [mem_insert, mem_singleton] using hmem
  -- `p` and `q` are not adjacent: otherwise the link of the corner closes up after four vertices
  have hnpq : ¬ C.G.Adj p q := by
    intro hadj
    have hle : C.G.degree (C.outer (i + 1)) ≤ 4 := by
      refine (h.degree_le_of_closed {C.outer i, C.outer (i + 1 + 1), p, q} (C.outer_adj' i)
        (by simp) ?_).trans hcard.le
      intro z w hz hvz hvw hzw
      simp only [mem_insert, mem_singleton] at hz ⊢
      rcases hz with hz | hz | hz | hz
      · rw [hz] at hzw
        exact Or.inr (Or.inr (Or.inl (h.common_unique (C.outer_adj' i) (C.isOuterEdge_succ' i)
          ⟨hvw, hzw⟩ ⟨hp.2, hp.1⟩)))
      · rw [hz] at hzw
        exact Or.inr (Or.inr (Or.inr (h.common_unique (C.outer_adj (i + 1))
          (C.isOuterEdge_succ (i + 1)) ⟨hvw, hzw⟩ hq)))
      · rw [hz] at hzw
        rcases h.common_eq hp.2 (not_isOuterEdge_of_ne hpo) (hqo i).symm
          ⟨C.outer_adj' i, hp.1.symm⟩ ⟨hq.1, hadj⟩ ⟨hvw, hzw⟩ with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inr (Or.inr e))
      · rw [hz] at hzw
        rcases h.common_eq hq.1 (not_isOuterEdge_of_ne hqo) (hpo _).symm
          ⟨C.outer_adj (i + 1), hq.2.symm⟩ ⟨hp.2, hadj.symm⟩ ⟨hvw, hzw⟩ with e | e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr (Or.inl e))
    omega
  have hpx : C.G.Adj p x := by
    obtain ⟨y, hy, hvy, hpy⟩ := h.exists_common_ne hp.2 (not_isOuterEdge_of_ne hpo) (C.outer i)
    rcases hnbr y hvy with e | e | e | e | e
    · rw [e] at hpy
      exact hpy
    · exact absurd e hy
    · rw [e] at hpy
      exact absurd (h.common_unique (C.outer_adj (i + 1)) (C.isOuterEdge_succ (i + 1))
        ⟨hp.2, hpy.symm⟩ hq) hpq
    · rw [e] at hpy
      exact absurd hpy C.G.irrefl
    · rw [e] at hpy
      exact absurd hpy hnpq
  have hqx : C.G.Adj q x := by
    obtain ⟨y, hy, hvy, hqy⟩ :=
      h.exists_common_ne hq.1 (not_isOuterEdge_of_ne hqo) (C.outer (i + 1 + 1))
    rcases hnbr y hvy with e | e | e | e | e
    · rw [e] at hqy
      exact hqy
    · rw [e] at hqy
      exact absurd (h.common_unique (C.outer_adj i) (C.isOuterEdge_succ i) hp
        ⟨hqy.symm, hq.1⟩) hpq
    · exact absurd e hy
    · rw [e] at hqy
      exact absurd hqy.symm hnpq
    · rw [e] at hqy
      exact absurd hqy C.G.irrefl
  have hxo : ∀ j, x ≠ C.outer j := by
    intro j hj
    rw [hj] at hvx hx1 hx2
    rcases hind.eq_of_adj hvx with e | e
    · exact hx2 (by rw [e])
    · exact hx1 (by rw [add_right_cancel e])
  exact ⟨x, hxo, hx3, hx4, hvx, hpx, hqx,
    fun hadj => hx3 (h.common_unique (C.outer_adj i) (C.isOuterEdge_succ i) ⟨hadj, hvx⟩ hp),
    fun hadj => hx4 (h.common_unique (C.outer_adj (i + 1)) (C.isOuterEdge_succ (i + 1))
      ⟨hvx, hadj⟩ hq),
    hnbr⟩

end IsDisk

end MarkedGraph

/-! ### The graph inside the marked cycle -/

/-- The vertices off the marked cycle. -/
abbrev Inner (C : MarkedGraph) : Type := {v : C.V // ∀ i, C.outer i ≠ v}

/-- The graph induced on the vertices off the marked cycle. -/
def innerGraph (C : MarkedGraph) : SimpleGraph (Inner C) where
  Adj p q := C.G.Adj p.1 q.1
  symm := ⟨fun _ _ h => C.G.symm.symm _ _ h⟩
  loopless := ⟨fun _ h => C.G.irrefl h⟩

instance (C : MarkedGraph) : DecidableRel (innerGraph C).Adj :=
  fun p q => inferInstanceAs (Decidable (C.G.Adj p.1 q.1))

/-- The graph induced on the vertices off the marked cycle, with a marked 5-cycle. -/
@[reducible] def innerMarked (C : MarkedGraph) (o : Fin 5 → Inner C) (hinj : Function.Injective o)
    (hadj : ∀ i, C.G.Adj (o i).1 (o (i + 1)).1) : MarkedGraph5 where
  V := Inner C
  G := innerGraph C
  outer := o
  outer_injective := hinj
  outer_adj := hadj

/-- The identification of the inner vertices and the four annulus vertices with the vertices of
`C`. -/
def innerMap (C : MarkedGraph) : Inner C ⊕ NewD → C.V
  | inl p => p.1
  | inr n => C.outer (newDIndex n)

theorem newDIndex_injective : ∀ n m : NewD, newDIndex n = newDIndex m → n = m := by decide

theorem newDIndex_newDOf : ∀ i : Fin 4, newDIndex (newDOf i) = i := by decide

theorem cycleDAdj_iff : ∀ n m : NewD, cycleDAdj n m = true ↔
    (newDIndex m = newDIndex n + 1 ∨ newDIndex n = newDIndex m + 1) := by decide

theorem innerMap_bijective (C : MarkedGraph) : Function.Bijective (innerMap C) := by
  constructor
  · rintro (p | n) (q | m) hpq
    · exact congrArg inl (Subtype.ext hpq)
    · exact absurd hpq.symm (p.2 _)
    · exact absurd hpq (q.2 _)
    · exact congrArg inr (newDIndex_injective _ _ (C.outer_injective hpq))
  · intro y
    by_cases hy : ∀ i, C.outer i ≠ y
    · exact ⟨inl ⟨y, hy⟩, rfl⟩
    · obtain ⟨i, hi⟩ := not_forall.1 hy
      obtain rfl := not_not.1 hi
      exact ⟨inr (newDOf i), congrArg C.outer (newDIndex_newDOf i)⟩

/-- If the marked cycle of `C` is induced and its vertices are joined to the inner vertices
`o 0, …, o 4` as in the annulus, then `C` is the annulus glued onto its inner graph. -/
theorem innerMarked_iso (C : MarkedGraph) (hind : C.OuterInduced) (o : Fin 5 → Inner C)
    (hinj : Function.Injective o) (hadj : ∀ i, C.G.Adj (o i).1 (o (i + 1)).1)
    (n0 : ∀ y : Inner C, C.G.Adj (C.outer 0) y.1 ↔ y = o 3 ∨ y = o 4)
    (n1 : ∀ y : Inner C, C.G.Adj (C.outer 1) y.1 ↔ y = o 1 ∨ y = o 2 ∨ y = o 3)
    (n2 : ∀ y : Inner C, C.G.Adj (C.outer 2) y.1 ↔ y = o 0 ∨ y = o 1)
    (n3 : ∀ y : Inner C, C.G.Adj (C.outer 3) y.1 ↔ y = o 0 ∨ y = o 4) :
    opD (innerMarked C o hinj hadj) ≃m C := by
  have hatt : ∀ (n : NewD) (y : Inner C),
      C.G.Adj (C.outer (newDIndex n)) y.1 ↔ attD (innerMarked C o hinj hadj) n y := by
    intro n y
    cases n
    · exact n0 y
    · exact n1 y
    · exact n2 y
    · exact n3 y
  refine ⟨{ toEquiv := Equiv.ofBijective (innerMap C) (innerMap_bijective C),
            map_rel_iff' := ?_ }, false, 0, ?_⟩
  · rintro (p | n) (q | m)
    · exact Iff.rfl
    · show C.G.Adj p.1 (C.outer (newDIndex m)) ↔ attD (innerMarked C o hinj hadj) m p
      exact (C.G.adj_comm _ _).trans (hatt m p)
    · show C.G.Adj (C.outer (newDIndex n)) q.1 ↔ attD (innerMarked C o hinj hadj) n q
      exact hatt n q
    · show C.G.Adj (C.outer (newDIndex n)) (C.outer (newDIndex m)) ↔ cycleDAdj n m = true
      rw [cycleDAdj_iff]
      constructor
      · exact hind.eq_of_adj
      · rintro (e | e)
        · rw [e]
          exact C.outer_adj _
        · rw [e]
          exact C.outer_adj' _
  · intro i
    fin_cases i <;> rfl

theorem injective_fin5 {α : Type*} (o : Fin 5 → α) (h01 : o 0 ≠ o 1) (h02 : o 0 ≠ o 2)
    (h03 : o 0 ≠ o 3) (h04 : o 0 ≠ o 4) (h12 : o 1 ≠ o 2) (h13 : o 1 ≠ o 3) (h14 : o 1 ≠ o 4)
    (h23 : o 2 ≠ o 3) (h24 : o 2 ≠ o 4) (h34 : o 3 ≠ o 4) : Function.Injective o := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
      | rfl
      | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03
      | exact absurd hij h04 | exact absurd hij h12 | exact absurd hij h13
      | exact absurd hij h14 | exact absurd hij h23 | exact absurd hij h24
      | exact absurd hij h34
      | exact absurd hij.symm h01 | exact absurd hij.symm h02 | exact absurd hij.symm h03
      | exact absurd hij.symm h04 | exact absurd hij.symm h12 | exact absurd hij.symm h13
      | exact absurd hij.symm h14 | exact absurd hij.symm h23 | exact absurd hij.symm h24
      | exact absurd hij.symm h34

/-- **The fingerprint of the annulus.**  A triangulated disc whose boundary 4-cycle has vertices
of degrees `4, 5, 4, 4` is the annulus glued onto the graph induced on its internal vertices: the
inner neighbours of the four corners form a pentagon `v₁…v₅`, with `u₁ ~ v₄, v₅`,
`u₂ ~ v₂, v₃, v₄`, `u₃ ~ v₁, v₂` and `u₄ ~ v₁, v₅`. -/
theorem MarkedGraph.IsDisk.exists_opD_iso {C : MarkedGraph} (h : C.IsDisk)
    (d0 : C.outerDeg 0 = 4) (d1 : C.outerDeg 1 = 5) (d2 : C.outerDeg 2 = 4)
    (d3 : C.outerDeg 3 = 4) : ∃ F : MarkedGraph5, opD F ≃m C := by
  have hind : C.OuterInduced :=
    h.outerInduced_of_degree (by rw [d1]; norm_num) (by rw [d2]; norm_num)
  -- the third vertices of the triangles on the four edges of the marked cycle
  obtain ⟨a0, ha0⟩ := h.exists_apex 0
  obtain ⟨a1, ha1⟩ := h.exists_apex 1
  obtain ⟨a2, ha2⟩ := h.exists_apex 2
  obtain ⟨a3, ha3⟩ := h.exists_apex 3
  have ha0 : C.G.Adj (C.outer 0) a0 ∧ C.G.Adj (C.outer 1) a0 := ha0
  have ha1 : C.G.Adj (C.outer 1) a1 ∧ C.G.Adj (C.outer 2) a1 := ha1
  have ha2 : C.G.Adj (C.outer 2) a2 ∧ C.G.Adj (C.outer 3) a2 := ha2
  have ha3 : C.G.Adj (C.outer 3) a3 ∧ C.G.Adj (C.outer 0) a3 := ha3
  have o0 := hind.apex_ne_outer (i := 0) ha0
  have o1 := hind.apex_ne_outer (i := 1) ha1
  have o2 := hind.apex_ne_outer (i := 2) ha2
  have o3 := hind.apex_ne_outer (i := 3) ha3
  have g0 : 4 ≤ C.outerDeg 0 := d0.ge
  have g1 : 4 ≤ C.outerDeg 1 := by rw [d1]; norm_num
  have g2 : 4 ≤ C.outerDeg 2 := d2.ge
  have g3 : 4 ≤ C.outerDeg 3 := d3.ge
  have e01 : a0 ≠ a1 := h.apex_ne hind (i := 0) ha0 ha1 g1
  have e12 : a1 ≠ a2 := h.apex_ne hind (i := 1) ha1 ha2 g2
  have e23 : a2 ≠ a3 := h.apex_ne hind (i := 2) ha2 ha3 g3
  have e30 : a3 ≠ a0 := h.apex_ne hind (i := 3) ha3 ha0 g0
  have e02 : a0 ≠ a2 := h.apex_ne_opposite hind (i := 0) ha0 ha2 g1
  have e13 : a1 ≠ a3 := h.apex_ne_opposite hind (i := 1) ha1 ha3 g2
  -- the corners
  obtain ⟨x, hxo, hx0, hx1, hvx, h0x, h1x, hx_0, hx_2, c1⟩ :
      ∃ x, (∀ j, x ≠ C.outer j) ∧ x ≠ a0 ∧ x ≠ a1 ∧ C.G.Adj (C.outer 1) x ∧ C.G.Adj a0 x ∧
        C.G.Adj a1 x ∧ ¬ C.G.Adj (C.outer 0) x ∧ ¬ C.G.Adj (C.outer 2) x ∧
        ∀ y, C.G.Adj (C.outer 1) y →
          y = x ∨ y = C.outer 0 ∨ y = C.outer 2 ∨ y = a0 ∨ y = a1 :=
    h.corner_five hind (i := 0) ha0 ha1 d1
  obtain ⟨h12, c2⟩ : C.G.Adj a1 a2 ∧ ∀ y, C.G.Adj (C.outer 2) y →
      y = C.outer 1 ∨ y = C.outer 3 ∨ y = a1 ∨ y = a2 :=
    h.corner_four hind (i := 1) ha1 ha2 d2
  obtain ⟨h23, c3⟩ : C.G.Adj a2 a3 ∧ ∀ y, C.G.Adj (C.outer 3) y →
      y = C.outer 2 ∨ y = C.outer 0 ∨ y = a2 ∨ y = a3 :=
    h.corner_four hind (i := 2) ha2 ha3 d3
  obtain ⟨h30, c0⟩ : C.G.Adj a3 a0 ∧ ∀ y, C.G.Adj (C.outer 0) y →
      y = C.outer 3 ∨ y = C.outer 1 ∨ y = a3 ∨ y = a0 :=
    h.corner_four hind (i := 3) ha3 ha0 d0
  have hx2 : x ≠ a2 := fun e => hx_2 (e ▸ ha2.1)
  have hx3 : x ≠ a3 := fun e => hx_0 (e ▸ ha3.2)
  -- the pentagon `v₁ v₂ v₃ v₄ v₅ = a2 a1 x a0 a3`
  let o : Fin 5 → Inner C :=
    ![⟨a2, fun j => (o2 j).symm⟩, ⟨a1, fun j => (o1 j).symm⟩, ⟨x, fun j => (hxo j).symm⟩,
      ⟨a0, fun j => (o0 j).symm⟩, ⟨a3, fun j => (o3 j).symm⟩]
  have val : ∀ {p q : Inner C}, p.1 ≠ q.1 → p ≠ q := fun hne e => hne (congrArg Subtype.val e)
  have hinj : Function.Injective o :=
    injective_fin5 o (val e12.symm) (val hx2.symm) (val e02.symm) (val e23) (val hx1.symm)
      (val e01.symm) (val e13) (val hx0) (val hx3) (val e30.symm)
  have hadj : ∀ i, C.G.Adj (o i).1 (o (i + 1)).1 := by
    intro i
    fin_cases i
    · exact h12.symm
    · exact h1x
    · exact h0x.symm
    · exact h30.symm
    · exact h23.symm
  have ext : ∀ {y p : Inner C}, y.1 = p.1 → y = p := fun e => Subtype.ext e
  refine ⟨innerMarked C o hinj hadj, innerMarked_iso C hind o hinj hadj ?_ ?_ ?_ ?_⟩
  · intro y
    constructor
    · intro hy
      rcases c0 y.1 hy with e | e | e | e
      · exact absurd e.symm (y.2 3)
      · exact absurd e.symm (y.2 1)
      · exact Or.inr (ext e)
      · exact Or.inl (ext e)
    · rintro (rfl | rfl)
      · exact ha0.1
      · exact ha3.2
  · intro y
    constructor
    · intro hy
      rcases c1 y.1 hy with e | e | e | e | e
      · exact Or.inr (Or.inl (ext e))
      · exact absurd e.symm (y.2 0)
      · exact absurd e.symm (y.2 2)
      · exact Or.inr (Or.inr (ext e))
      · exact Or.inl (ext e)
    · rintro (rfl | rfl | rfl)
      · exact ha1.1
      · exact hvx
      · exact ha0.2
  · intro y
    constructor
    · intro hy
      rcases c2 y.1 hy with e | e | e | e
      · exact absurd e.symm (y.2 1)
      · exact absurd e.symm (y.2 3)
      · exact Or.inr (ext e)
      · exact Or.inl (ext e)
    · rintro (rfl | rfl)
      · exact ha2.1
      · exact ha1.2
  · intro y
    constructor
    · intro hy
      rcases c3 y.1 hy with e | e | e | e
      · exact absurd e.symm (y.2 2)
      · exact absurd e.symm (y.2 0)
      · exact Or.inl (ext e)
      · exact Or.inr (ext e)
    · rintro (rfl | rfl)
      · exact ha2.2
      · exact ha3.1

/-! ### The converse of Lemma 14 -/

section Converse

variable {F : MarkedGraph5}

theorem opD_adj_inl {a c : F.V} (h : F.G.Adj a c) : (opD F).G.Adj (inl a) (inl c) := h

theorem opD_adj_inl_inr {a : F.V} {n : NewD} (h : attD F n a) : (opD F).G.Adj (inl a) (inr n) := h

theorem opD_adj_inr_inl {a : F.V} {n : NewD} (h : attD F n a) : (opD F).G.Adj (inr n) (inl a) := h

theorem opD_adj_inr {n m : NewD} (h : cycleDAdj n m = true) : (opD F).G.Adj (inr n) (inr m) := h

/-- No edge at a vertex of `F` is on the marked cycle of `opD F`. -/
theorem opD_not_isOuterEdge_inl (F : MarkedGraph5) (a : F.V) (y : (opD F).V) :
    ¬ (opD F).IsOuterEdge (inl a) y := by
  rintro ⟨i, ⟨h, -⟩ | ⟨-, h⟩⟩
  · fin_cases i <;> exact Sum.inl_ne_inr h
  · fin_cases i <;> exact Sum.inl_ne_inr h

theorem opD_five_le_degree_inl (hD : (opD F).IsCandidate) (a : F.V) :
    5 ≤ (opD F).G.degree (inl a) := by
  refine hD.internal_degree _ ?_
  rintro ⟨i, hi⟩
  fin_cases i <;> exact Sum.inr_ne_inl hi

/-- If `opD F` is a 4-candidate, the marked 5-cycle of `F` has no chord: a chord `vₘ₋₁vₘ₊₁` would
close the link of `vₘ` in `opD F` into a cycle of length at most four. -/
theorem opD_no_chord (hD : (opD F).IsCandidate) :
    ¬ F.G.Adj (F.outer 4) (F.outer 1) ∧ ¬ F.G.Adj (F.outer 0) (F.outer 2) ∧
      ¬ F.G.Adj (F.outer 1) (F.outer 3) ∧ ¬ F.G.Adj (F.outer 2) (F.outer 4) ∧
      ¬ F.G.Adj (F.outer 3) (F.outer 0) := by
  have hno := opD_not_isOuterEdge_inl F
  have h5 := opD_five_le_degree_inl hD
  refine ⟨fun hch => ?_, fun hch => ?_, fun hch => ?_, fun hch => ?_, fun hch => ?_⟩
  · -- the link of `v₁` : `v₅ u₄ u₃ v₂`
    have hle := hD.toIsDisk.degree_le_four_of_link_cycle (hno (F.outer 0))
      (opD_adj_inl (F.outer_adj 4).symm) (opD_adj_inl_inr (n := .u4) (Or.inl rfl))
      (opD_adj_inl_inr (n := .u3) (Or.inl rfl)) (opD_adj_inl (F.outer_adj 0))
      (opD_adj_inl_inr (n := .u4) (Or.inr rfl)) (opD_adj_inr (n := .u4) (m := .u3) rfl)
      (opD_adj_inr_inl (n := .u3) (Or.inr rfl)) (opD_adj_inl hch.symm)
      Sum.inl_ne_inr Sum.inr_ne_inl
    have := h5 (F.outer 0)
    omega
  · -- the link of `v₂` : `v₁ u₃ u₂ v₃`
    have hle := hD.toIsDisk.degree_le_four_of_link_cycle (hno (F.outer 1))
      (opD_adj_inl (F.outer_adj 0).symm) (opD_adj_inl_inr (n := .u3) (Or.inr rfl))
      (opD_adj_inl_inr (n := .u2) (Or.inl rfl)) (opD_adj_inl (F.outer_adj 1))
      (opD_adj_inl_inr (n := .u3) (Or.inl rfl)) (opD_adj_inr (n := .u3) (m := .u2) rfl)
      (opD_adj_inr_inl (n := .u2) (Or.inr (Or.inl rfl))) (opD_adj_inl hch.symm)
      Sum.inl_ne_inr Sum.inr_ne_inl
    have := h5 (F.outer 1)
    omega
  · -- the link of `v₃` : `v₂ u₂ v₄`
    have hle := hD.toIsDisk.degree_le_three_of_link_triangle (hno (F.outer 2))
      (opD_adj_inl (F.outer_adj 1).symm) (opD_adj_inl_inr (n := .u2) (Or.inr (Or.inl rfl)))
      (opD_adj_inl (F.outer_adj 2))
      (opD_adj_inl_inr (n := .u2) (Or.inl rfl)) (opD_adj_inr_inl (n := .u2) (Or.inr (Or.inr rfl)))
      (opD_adj_inl hch.symm)
    have := h5 (F.outer 2)
    omega
  · -- the link of `v₄` : `v₃ u₂ u₁ v₅`
    have hle := hD.toIsDisk.degree_le_four_of_link_cycle (hno (F.outer 3))
      (opD_adj_inl (F.outer_adj 2).symm) (opD_adj_inl_inr (n := .u2) (Or.inr (Or.inr rfl)))
      (opD_adj_inl_inr (n := .u1) (Or.inl rfl)) (opD_adj_inl (F.outer_adj 3))
      (opD_adj_inl_inr (n := .u2) (Or.inr (Or.inl rfl))) (opD_adj_inr (n := .u2) (m := .u1) rfl)
      (opD_adj_inr_inl (n := .u1) (Or.inr rfl)) (opD_adj_inl hch.symm)
      Sum.inl_ne_inr Sum.inr_ne_inl
    have := h5 (F.outer 3)
    omega
  · -- the link of `v₅` : `v₄ u₁ u₄ v₁`
    have hle := hD.toIsDisk.degree_le_four_of_link_cycle (hno (F.outer 4))
      (opD_adj_inl (F.outer_adj 3).symm) (opD_adj_inl_inr (n := .u1) (Or.inr rfl))
      (opD_adj_inl_inr (n := .u4) (Or.inr rfl)) (opD_adj_inl (F.outer_adj 4))
      (opD_adj_inl_inr (n := .u1) (Or.inl rfl)) (opD_adj_inr (n := .u1) (m := .u4) rfl)
      (opD_adj_inr_inl (n := .u4) (Or.inl rfl)) (opD_adj_inl hch.symm)
      Sum.inl_ne_inr Sum.inr_ne_inl
    have := h5 (F.outer 4)
    omega

/-- A pair of indices of a 5-cycle is equal, consecutive, or a chord. -/
theorem fin5_pair : ∀ i j : Fin 5, (j = i + 1 ∨ i = j + 1) ∨ i = j ∨
    (i = 4 ∧ j = 1) ∨ (i = 1 ∧ j = 4) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
    (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
    (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) := by
  decide

/-- If `opD F` is a 4-candidate, the marked 5-cycle of `F` is induced. -/
theorem outerInduced_of_opD (hD : (opD F).IsCandidate) : F.OuterInduced := by
  obtain ⟨h41, h02, h13, h24, h30⟩ := opD_no_chord hD
  intro i j hij
  rcases fin5_pair i j with h | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact absurd hij F.G.irrefl
  · exact absurd hij h41
  · exact absurd hij.symm h41
  · exact absurd hij h02
  · exact absurd hij.symm h02
  · exact absurd hij h13
  · exact absurd hij.symm h13
  · exact absurd hij h24
  · exact absurd hij.symm h24
  · exact absurd hij h30
  · exact absurd hij.symm h30

/-- Any two vertices of the marked 5-cycle are joined by a path. -/
theorem MarkedGraph5.outer_rtg (F : MarkedGraph5) (i j : Fin 5) :
    Relation.ReflTransGen F.G.Adj (F.outer i) (F.outer j) := by
  have key : ∀ j : Fin 5, Relation.ReflTransGen F.G.Adj (F.outer 0) (F.outer j) := by
    intro j
    have h01 : Relation.ReflTransGen F.G.Adj (F.outer 0) (F.outer 1) :=
      Relation.ReflTransGen.single (F.outer_adj 0)
    have h02 : Relation.ReflTransGen F.G.Adj (F.outer 0) (F.outer 2) := h01.tail (F.outer_adj 1)
    have h03 : Relation.ReflTransGen F.G.Adj (F.outer 0) (F.outer 3) := h02.tail (F.outer_adj 2)
    have h04 : Relation.ReflTransGen F.G.Adj (F.outer 0) (F.outer 4) := h03.tail (F.outer_adj 3)
    fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact h01
    · exact h02
    · exact h03
    · exact h04
  exact (rtg_symm (fun _ _ h => h.symm) (key i)).trans (key j)

/-- If `opD F` is connected, so is `F`: a path may be rerouted along the marked 5-cycle. -/
theorem connected_of_opD (hD : (opD F).G.Connected) : F.G.Connected := by
  have : Nonempty F.V := ⟨F.outer 0⟩
  refine ⟨fun a c => ?_⟩
  rw [SimpleGraph.reachable_iff_reflTransGen]
  have r := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (hD.preconnected (inl a) (inl c))
  refine rtg_lift (r := (opD F).G.Adj) (Sum.elim id fun _ => F.outer 0) ?_ r
  rintro (x | n) (y | m) hxy
  · have hxy' : F.G.Adj x y := hxy
    exact Relation.ReflTransGen.single hxy'
  · obtain ⟨j, -, rfl⟩ := (attD_iff F m x).1 hxy
    exact F.outer_rtg j 0
  · obtain ⟨j, -, rfl⟩ := (attD_iff F n y).1 hxy
    exact F.outer_rtg 0 j
  · exact Relation.ReflTransGen.refl

/-- Euler's formula for `F` follows from that for `opD F`. -/
theorem euler_of_opD (hD : (opD F).IsCandidate) :
    F.G.edgeFinset.card + 8 = 3 * Fintype.card F.V := by
  have h1 := (glue F.G cycleD (attD F)).sum_degrees_eq_twice_card_edges
  have h2 := F.G.sum_degrees_eq_twice_card_edges
  have h3 := glue_sum_degree (G := F.G) (H := cycleD) (adj := cycleDAdj) F.outer_injective
    (fun _ _ => Iff.rfl) (attD_iff F)
  have h4 : (glue F.G cycleD (attD F)).edgeFinset.card + 7 = 3 * Fintype.card (F.V ⊕ NewD) :=
    hD.euler
  have h5 := annulus_good.euler
  have h6 : Fintype.card (F.V ⊕ NewD) = Fintype.card F.V + Fintype.card NewD := Fintype.card_sum
  have h7 : Fintype.card NewD = 4 := rfl
  omega

theorem opD_commonCount_inl_inl (F : MarkedGraph5) (a c : F.V) :
    (opD F).commonCount (inl a) (inl c)
      = F.commonCount a c + (univ.filter fun n => attD F n a ∧ attD F n c).card := by
  unfold MarkedGraph.commonCount MarkedGraph5.commonCount
  rw [card_filter_sum]
  rfl

/-- The triangles of `F` on an edge of `F` are those of `opD F`, except for the one through an
annulus vertex when the edge is on the marked 5-cycle. -/
theorem commonCount_of_opD (hD : (opD F).IsCandidate) (hind : F.OuterInduced) {a c : F.V}
    (hac : F.G.Adj a c) :
    (F.IsOuterEdge a c → F.commonCount a c = 1) ∧ (¬ F.IsOuterEdge a c → F.commonCount a c = 2) := by
  have h1 := opD_commonCount_inl_inl F a c
  have h2 : (opD F).commonCount (inl a) (inl c) = 2 :=
    hD.edge_inner _ _ hac (opD_not_isOuterEdge_inl F a _)
  have h3 := card_att_pair (G := F.G) (att := attD F) F.outer_injective hind (attD_iff F)
    annulus_good.base_edge hac
  constructor
  · intro ho
    have ho' : ∃ i, (a = F.outer i ∧ c = F.outer (i + 1)) ∨ (c = F.outer i ∧ a = F.outer (i + 1)) :=
      ho
    rw [ite_eq_left ho'] at h3
    omega
  · intro ho
    have ho' : ¬ ∃ i, (a = F.outer i ∧ c = F.outer (i + 1)) ∨
        (c = F.outer i ∧ a = F.outer (i + 1)) := ho
    rw [ite_eq_right ho'] at h3
    omega

theorem internal_degree_of_opD (hD : (opD F).IsCandidate) (v : F.V) (hv : v ∉ Set.range F.outer) :
    5 ≤ F.G.degree v := by
  have h1 := opD_five_le_degree_inl hD v
  have h2 : (opD F).G.degree (inl v) = F.G.degree v + (univ.filter fun n => attD F n v).card :=
    glue_degree_inl _ _ _ _
  have h3 : (univ.filter fun n => attD F n v).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro n _ hn
    obtain ⟨j, -, rfl⟩ := (attD_iff F n v).1 hn
    exact hv ⟨j, rfl⟩
  omega

/-- The link of `v` in `F`, as a graph. -/
def MarkedGraph5.linkGraph (F : MarkedGraph5) (v : F.V) : SimpleGraph F.V where
  Adj x y := F.LinkAdj v x y
  symm := ⟨fun _ _ h => MarkedGraph5.linkAdj_symm h⟩
  loopless := ⟨fun _ h => F.G.irrefl h.1⟩

instance (F : MarkedGraph5) (v : F.V) : DecidableRel (F.linkGraph v).Adj :=
  fun x y => inferInstanceAs (Decidable (F.LinkAdj v x y))

/-- The degree of `x` in the link of `v` is the number of triangles on the edge `vx`. -/
theorem MarkedGraph5.linkGraph_degree (F : MarkedGraph5) (v x : F.V) :
    (F.linkGraph v).degree x = if F.G.Adj v x then F.commonCount v x else 0 := by
  rw [degree_eq_card_filter]
  split_ifs with hvx
  · show (univ.filter fun y => F.LinkAdj v x y).card
      = (univ.filter fun y => F.G.Adj v y ∧ F.G.Adj x y).card
    exact card_filter_congr' fun y => ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, hvx, h.1⟩⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun y _ h => hvx h.2.1

/-- If every edge of the marked 5-cycle of `F` lies in one triangle and every other edge in two,
then the two neighbours of `vⱼ₊₁` on the marked cycle are joined by a path in the link of `vⱼ₊₁`:
they are the only two vertices of odd degree of the link. -/
theorem MarkedGraph5.link_path (F : MarkedGraph5)
    (hin : ∀ a b, F.G.Adj a b → ¬ F.IsOuterEdge a b → F.commonCount a b = 2)
    (hout : ∀ a b, F.G.Adj a b → F.IsOuterEdge a b → F.commonCount a b = 1) (j : Fin 5) :
    Relation.ReflTransGen (F.LinkAdj (F.outer (j + 1))) (F.outer j) (F.outer (j + 1 + 1)) := by
  refine rtg_of_odd_degree (F.linkGraph (F.outer (j + 1))) ?_ ?_
  · rw [F.linkGraph_degree, ite_eq_left (F.outer_adj j).symm,
      hout _ _ (F.outer_adj j).symm ⟨j, Or.inr ⟨rfl, rfl⟩⟩]
    exact odd_one
  · intro x hx hx'
    rw [F.linkGraph_degree]
    split_ifs with hvx
    · have hno : ¬ F.IsOuterEdge (F.outer (j + 1)) x := by
        rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · have e : j + 1 = i := F.outer_injective h1
          rw [← e] at h2
          exact hx' h2
        · have e : j = i := add_right_cancel (F.outer_injective h2)
          rw [← e] at h1
          exact hx h1
      rw [hin _ _ hvx hno]
      exact even_two
    · exact Even.zero

/-- The links of the vertices of `F` are connected, if those of `opD F` are. -/
theorem link_connected_of_opD (hD : (opD F).IsCandidate) (hind : F.OuterInduced)
    (hpath : ∀ j,
      Relation.ReflTransGen (F.LinkAdj (F.outer (j + 1))) (F.outer j) (F.outer (j + 1 + 1)))
    (v a c : F.V) (ha : F.G.Adj v a) (hc : F.G.Adj v c) :
    Relation.ReflTransGen (F.LinkAdj v) a c := by
  have r := hD.link_connected (inl v) (inl a) (inl c) ha hc
  -- a vertex `w` of the link of `v` in `F` to which the annulus vertices are sent
  obtain ⟨w, hw⟩ : ∃ w : F.V, ∀ n x, attD F n v → attD F n x → F.G.Adj v x →
      Relation.ReflTransGen (F.LinkAdj v) x w := by
    by_cases hv : ∃ m, v = F.outer m
    · obtain ⟨m, rfl⟩ := hv
      refine ⟨F.outer (m + 1), fun n x _ hx hvx => ?_⟩
      obtain ⟨j, -, rfl⟩ := (attD_iff F n x).1 hx
      rcases hind m j hvx with rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact hpath j
    · refine ⟨v, fun n x hn _ _ => ?_⟩
      obtain ⟨m, -, rfl⟩ := (attD_iff F n v).1 hn
      exact absurd ⟨m, rfl⟩ hv
  refine rtg_lift (r := (opD F).LinkAdj (inl v)) (Sum.elim id fun _ => w) ?_ r
  rintro (x | n) (y | m) ⟨hxy, hvx, hvy⟩
  · have hl : F.LinkAdj v x y := ⟨hxy, hvx, hvy⟩
    exact Relation.ReflTransGen.single hl
  · exact hw m x hvy hxy hvx
  · exact rtg_symm (fun _ _ => MarkedGraph5.linkAdj_symm) (hw n y hvx hxy hvy)
  · exact Relation.ReflTransGen.refl

/-- **The converse of Lemma 14.**  If the annulus glued onto `F` is a 4-candidate, then `F` is a
5-candidate, its outer cycle `v₁…v₅` is induced, and `v₃` has degree at least four. -/
theorem isCandidate_of_opD_isCandidate {F : MarkedGraph5} (hD : (opD F).IsCandidate) :
    F.IsCandidate ∧ F.OuterInduced ∧ 4 ≤ F.G.degree (F.outer 2) := by
  have hind := outerInduced_of_opD hD
  have hin : ∀ a b, F.G.Adj a b → ¬ F.IsOuterEdge a b → F.commonCount a b = 2 :=
    fun a b hab hno => (commonCount_of_opD hD hind hab).2 hno
  have hout : ∀ a b, F.G.Adj a b → F.IsOuterEdge a b → F.commonCount a b = 1 :=
    fun a b hab ho => (commonCount_of_opD hD hind hab).1 ho
  exact ⟨{ connected := connected_of_opD hD.connected
           euler := euler_of_opD hD
           edge_inner := hin
           edge_outer := hout
           link_connected := link_connected_of_opD hD hind (F.link_path hin hout)
           internal_degree := internal_degree_of_opD hD },
    hind, four_le_degree_of_opD_isCandidate hD⟩

/-- **Lemma 14 and its converse.**  The annulus glued onto `F` is a 4-candidate if and only if `F`
is a 5-candidate whose outer cycle `v₁…v₅` is induced and in which `v₃` has degree at least
four. -/
theorem opD_isCandidate_iff (F : MarkedGraph5) :
    (opD F).IsCandidate ↔ F.IsCandidate ∧ F.OuterInduced ∧ 4 ≤ F.G.degree (F.outer 2) :=
  ⟨isCandidate_of_opD_isCandidate, fun h => opD_isCandidate h.1 h.2.1 h.2.2⟩

end Converse

/-! ### The characterisation -/

theorem fin4_rot : ∀ i : Fin 4,
    1 + (i - 1) = i ∧ 0 + (i - 1) ≠ i ∧ 2 + (i - 1) ≠ i ∧ 3 + (i - 1) ≠ i := by decide

/-- **The fingerprint of the annulus, for 4-candidates.**  A 4-candidate whose outer vertices have
degrees `5, 4, 4, 4` is the annulus glued onto a 5-candidate whose outer cycle `v₁…v₅` is induced
and in which `v₃` has degree at least four. -/
theorem exists_opD_of_signature {C : MarkedGraph} (hC : C.IsCandidate)
    (hs : C.HasSignature4445) :
    ∃ F : MarkedGraph5, F.IsCandidate ∧ F.OuterInduced ∧ 4 ≤ F.G.degree (F.outer 2) ∧
      (opD F ≃m C) := by
  obtain ⟨i, hi, hj⟩ := hs
  obtain ⟨e1, e0, e2, e3⟩ := fin4_rot i
  -- relabel the outer cycle so that the vertex of degree five is `outer 1`
  have hiso := C.rotate_iso (i - 1)
  have hC' := hiso.isCandidate hC
  have d0 : (C.rotate (i - 1)).outerDeg 0 = 4 := hj _ e0
  have d1 : (C.rotate (i - 1)).outerDeg 1 = 5 := by
    show C.outerDeg (1 + (i - 1)) = 5
    rw [e1]
    exact hi
  have d2 : (C.rotate (i - 1)).outerDeg 2 = 4 := hj _ e2
  have d3 : (C.rotate (i - 1)).outerDeg 3 = 4 := hj _ e3
  obtain ⟨F, hF⟩ := hC'.toIsDisk.exists_opD_iso d0 d1 d2 d3
  have hF' : opD F ≃m C := hF.trans hiso.symm
  obtain ⟨h1, h2, h3⟩ := isCandidate_of_opD_isCandidate (hF'.symm.isCandidate hC)
  exact ⟨F, h1, h2, h3, hF'⟩

/-- A marked graph is a 4-candidate with outer degrees `5, 4, 4, 4` if and only if it is the
annulus glued onto a 5-candidate whose outer cycle `v₁…v₅` is induced and in which `v₃` has degree
at least four. -/
theorem candidate_signature_iff (C : MarkedGraph) :
    (C.IsCandidate ∧ C.HasSignature4445) ↔
      ∃ F : MarkedGraph5, F.IsCandidate ∧ F.OuterInduced ∧ 4 ≤ F.G.degree (F.outer 2) ∧
        (opD F ≃m C) := by
  constructor
  · rintro ⟨hC, hs⟩
    exact exists_opD_of_signature hC hs
  · rintro ⟨F, h1, h2, h3, hiso⟩
    exact ⟨hiso.isCandidate (opD_isCandidate h1 h2 h3),
      hiso.symm.hasSignature4445 (opD_hasSignature F)⟩

/-- **Counterexamples with the fingerprint of the annulus are exactly the annulus gluings onto
cores.**  A marked graph is a bichromatic-forbidding 4-candidate with outer degrees `5, 4, 4, 4`
if and only if it is the annulus glued onto a core.  This holds at every order; no enumeration is
involved. -/
theorem signature_iff_core (C : MarkedGraph) :
    (C.IsCandidate ∧ C.BichromaticForbidding ∧ C.HasSignature4445) ↔
      ∃ F : MarkedGraph5, F.IsCore ∧ (opD F ≃m C) := by
  constructor
  · rintro ⟨hC, hb, hs⟩
    obtain ⟨F, h1, h2, h3, hiso⟩ := exists_opD_of_signature hC hs
    exact ⟨F, ⟨h1, h2, h3, (opD_bichromaticForbidding_iff F).1 (hiso.symm.bichromaticForbidding hb)⟩,
      hiso⟩
  · rintro ⟨F, hF, hiso⟩
    exact ⟨hiso.isCandidate (opD_isCandidate hF.candidate hF.induced hF.degree),
      hiso.bichromaticForbidding ((opD_bichromaticForbidding_iff F).2 hF.paired),
      hiso.symm.hasSignature4445 (opD_hasSignature F)⟩

/-- A bichromatic-forbidding 4-candidate with outer degrees `5, 4, 4, 4` is a counterexample to
Conjecture 30, and it is the annulus glued onto a core. -/
theorem counterexample_of_signature {C : MarkedGraph} (hC : C.IsCandidate)
    (hb : C.BichromaticForbidding) (hs : C.HasSignature4445) :
    ¬ Generated C ∧ ∃ F : MarkedGraph5, F.IsCore ∧ (opD F ≃m C) :=
  ⟨not_generated_of_signature hs, (signature_iff_core C).1 ⟨hC, hb, hs⟩⟩

/-! ### Counterexamples that are not annulus gluings -/

/-- No graph obtained by Operation B is an annulus gluing: its outer vertices all have degree
four. -/
theorem opB_not_iso_opD (C : MarkedGraph) (F : MarkedGraph5) : ¬ (opD F ≃m opB C) :=
  fun h => opB_not_hasSignature C (h.symm.hasSignature4445 (opD_hasSignature F))

/-- **Not every counterexample is an annulus gluing.**  The members `G 1, G 2, …` of the infinite
family, on `23, 27, …` vertices, are counterexamples to Conjecture 30 that are not the annulus
glued onto any graph. -/
theorem G_succ_not_iso_opD (k : ℕ) (F : MarkedGraph5) : ¬ (opD F ≃m G (k + 1)) :=
  opB_not_iso_opD (G k) F

end Conjecture30
