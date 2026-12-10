import Conjecture30.Coloring

/-!
# Checking concrete graphs

Tools for verifying, by kernel computation, that an explicitly given graph is a 4-candidate:

* `MarkedGraph.ofNbrs` builds a marked graph on `Fin n` from neighbour lists;
* `MarkedGraph.isCandidate_of_certificate` reduces `IsCandidate` to decidable statements.  The
  only data that is not a plain property of the graph are a walk through all vertices (certifying
  connectedness) and, for every vertex, an ordering of its neighbours in which consecutive
  neighbours are adjacent (certifying that the link is connected); for a plane graph the latter is
  just the rotation system.
-/

open Finset

namespace Conjecture30

/-! ### Chains -/

section Chain

variable {V : Type*}

/-- Consecutive elements of the list are related by `r`. -/
def chainB (r : V → V → Bool) : List V → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => r a b && chainB r (b :: l)

theorem rtg_of_chainB (r : V → V → Bool) :
    ∀ (l : List V) (x : V), chainB r (x :: l) = true →
      ∀ a ∈ x :: l, Relation.ReflTransGen (fun a b => r a b = true) x a := by
  intro l
  induction l with
  | nil =>
    intro x _ a ha
    rw [List.mem_singleton] at ha
    rw [ha]
  | cons y l ih =>
    intro x h a ha
    simp only [chainB, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head h.1 (ih y h.2 a ha)

theorem rtg_symm {r : V → V → Prop} (hr : ∀ a b, r a b → r b a) {a b : V}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hr _ _ hbc) ih

theorem rtg_mono {r p : V → V → Prop} (h : ∀ a b, r a b → p a b) {a b : V}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

theorem rtg_map {W : Type*} {r : V → V → Prop} {p : W → W → Prop} (f : V → W)
    (h : ∀ a b, r a b → p (f a) (f b)) {a b : V} (hab : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen p (f a) (f b) := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

/-- A graph having a walk through all of its vertices is connected. -/
theorem connected_of_walk [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (walk : List V)
    (hchain : chainB (fun a b => decide (G.Adj a b)) walk = true) (hcover : ∀ v, v ∈ walk) :
    G.Connected := by
  obtain ⟨x, l, rfl⟩ : ∃ x l, walk = x :: l := by
    cases walk with
    | nil => exact absurd (hcover (Classical.arbitrary V)) (by simp)
    | cons x l => exact ⟨x, l, rfl⟩
  have key : ∀ a, G.Reachable x a := by
    intro a
    have h := rtg_of_chainB _ l x hchain a (hcover a)
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hbc ih => exact ih.trans (SimpleGraph.Adj.reachable (by simpa using hbc))
  exact ⟨fun u v => (key u).symm.trans (key v)⟩

end Chain

namespace MarkedGraph

variable (C : MarkedGraph)

instance (v x y : C.V) : Decidable (C.LinkAdj v x y) := by unfold LinkAdj; infer_instance

theorem linkAdj_symm {C : MarkedGraph} {v x y : C.V} (h : C.LinkAdj v x y) : C.LinkAdj v y x :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Links are connected as soon as every vertex has an ordering of its neighbours in which
consecutive neighbours are adjacent. -/
theorem link_connected_of_rot (rot : C.V → List C.V)
    (hrot : ∀ v, chainB (fun a b => decide (C.LinkAdj v a b)) (rot v) = true)
    (hcover : ∀ v a, C.G.Adj v a → a ∈ rot v) (v a b : C.V) (ha : C.G.Adj v a)
    (hb : C.G.Adj v b) : Relation.ReflTransGen (C.LinkAdj v) a b := by
  have hrv := hrot v
  have hca := hcover v a ha
  have hcb := hcover v b hb
  obtain ⟨x, l, hl⟩ : ∃ x l, rot v = x :: l := by
    cases h : rot v with
    | nil => rw [h] at hca; exact absurd hca (by simp)
    | cons x l => exact ⟨x, l, rfl⟩
  rw [hl] at hrv hca hcb
  have conv : ∀ c, c ∈ x :: l → Relation.ReflTransGen (C.LinkAdj v) x c := by
    intro c hc
    exact rtg_mono (fun p q hpq => by simpa using hpq) (rtg_of_chainB _ l x hrv c hc)
  exact (rtg_symm (fun _ _ => linkAdj_symm) (conv a hca)).trans (conv b hcb)

/-- A certificate that a marked graph is a 4-candidate, all of whose components are decidable. -/
theorem isCandidate_of_certificate (walk : List C.V) (rot : C.V → List C.V)
    (hwalk : chainB (fun a b => decide (C.G.Adj a b)) walk = true) (hcover : ∀ v, v ∈ walk)
    (hdeg : ∑ v, C.G.degree v + 14 = 6 * Fintype.card C.V)
    (hinner : ∀ a b, C.G.Adj a b → ¬ C.IsOuterEdge a b → C.commonCount a b = 2)
    (houter : ∀ a b, C.G.Adj a b → C.IsOuterEdge a b → C.commonCount a b = 1)
    (hrot : ∀ v, chainB (fun a b => decide (C.LinkAdj v a b)) (rot v) = true)
    (hrotcover : ∀ v a, C.G.Adj v a → a ∈ rot v)
    (hint : ∀ v, (∀ i, C.outer i ≠ v) → 5 ≤ C.G.degree v) : C.IsCandidate where
  connected := by
    have : Nonempty C.V := ⟨C.outer 0⟩
    exact connected_of_walk C.G walk hwalk hcover
  euler := by
    rw [C.G.sum_degrees_eq_twice_card_edges] at hdeg
    omega
  edge_inner := hinner
  edge_outer := houter
  link_connected := C.link_connected_of_rot rot hrot hrotcover
  internal_degree := fun v hv => hint v fun i hi => hv ⟨i, hi⟩

/-! ### Graphs from neighbour lists -/

/-- Adjacency read off from a table of neighbour lists. -/
def nbrAdj {n : ℕ} (L : List (List (Fin n))) (u v : Fin n) : Bool := (L.getD u.val []).contains v

/-- The simple graph on `Fin n` whose neighbour lists are `L`. -/
def nbrGraph {n : ℕ} (L : List (List (Fin n)))
    (hsymm : ∀ u v, nbrAdj L u v = true → nbrAdj L v u = true)
    (hirr : ∀ u, nbrAdj L u u = false) : SimpleGraph (Fin n) where
  Adj u v := nbrAdj L u v = true
  symm := ⟨hsymm⟩
  loopless := ⟨fun u h => by simp [hirr u] at h⟩

instance {n : ℕ} (L : List (List (Fin n))) (hsymm hirr) : DecidableRel (nbrGraph L hsymm hirr).Adj :=
  fun u v => inferInstanceAs (Decidable (nbrAdj L u v = true))

/-- The marked graph on `Fin n` whose neighbour lists are `L` and whose marked cycle is
`o 0, o 1, o 2, o 3`. -/
@[reducible] def ofNbrs (n : ℕ) (L : List (List (Fin n))) (o : Fin 4 → Fin n)
    (hsymm : ∀ u v, nbrAdj L u v = true → nbrAdj L v u = true)
    (hirr : ∀ u, nbrAdj L u u = false)
    (hinj : ∀ i j, o i = o j → i = j)
    (hadj : ∀ i, nbrAdj L (o i) (o (i + 1)) = true) : MarkedGraph where
  V := Fin n
  G := nbrGraph L hsymm hirr
  outer := o
  outer_injective := hinj
  outer_adj := hadj

end MarkedGraph

end Conjecture30
