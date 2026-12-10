import Conjecture30.Annulus

/-!
# 5-candidates and annulus gluings of concrete graphs

Infrastructure for Theorem 3 of the paper (every counterexample on at most 21 vertices is the
annulus glued onto a 5-candidate without paired colouring):

* `MarkedGraph5.IsCandidate` : the combinatorial description of 5-candidates, the analogue of
  `MarkedGraph.IsCandidate` for a marked 5-cycle (`|E| = 3|V| - 8`);
* `MarkedGraph5.isCandidate_of_certificate`, `MarkedGraph5.ofNbrs` : checking concrete graphs;
* `glueMap`, `glueInv` : the identification of `opD F` with a graph on `Fin n` whose marked cycle
  is `0 1 2 3`, when `F` is the graph induced on the vertices `4, …, n - 1`;
* `generated_not_iso_opD` : no generated graph is an annulus gluing.
-/

open Finset Sum

namespace Conjecture30

open MarkedGraph

namespace MarkedGraph5

variable (F : MarkedGraph5)

/-- `{a, b}` is one of the five edges of the marked cycle. -/
def IsOuterEdge (a b : F.V) : Prop :=
  ∃ i, (a = F.outer i ∧ b = F.outer (i + 1)) ∨ (b = F.outer i ∧ a = F.outer (i + 1))

instance (a b : F.V) : Decidable (F.IsOuterEdge a b) := by unfold IsOuterEdge; infer_instance

/-- The number of triangles of the graph containing the edge `ab`. -/
def commonCount (a b : F.V) : ℕ := (univ.filter fun x => F.G.Adj a x ∧ F.G.Adj b x).card

/-- Adjacency in the link of `v`: `x` and `y` are adjacent neighbours of `v`. -/
def LinkAdj (v x y : F.V) : Prop := F.G.Adj x y ∧ F.G.Adj v x ∧ F.G.Adj v y

instance (v x y : F.V) : Decidable (F.LinkAdj v x y) := by unfold LinkAdj; infer_instance

/-- A *5-candidate*: the clique complex of the graph is a triangulated disc whose boundary is the
marked 5-cycle (see `MarkedGraph.IsDisk`; here `|E| = 3|V| - 8`), and every vertex off the marked
cycle has degree at least five.  Equivalently: a plane graph whose outer face is bounded by the
marked 5-cycle, all of whose other faces are triangles, in which every triangle bounds a face and
every internal vertex has degree at least five. -/
structure IsCandidate : Prop where
  connected : F.G.Connected
  euler : F.G.edgeFinset.card + 8 = 3 * Fintype.card F.V
  edge_inner : ∀ a b, F.G.Adj a b → ¬ F.IsOuterEdge a b → F.commonCount a b = 2
  edge_outer : ∀ a b, F.G.Adj a b → F.IsOuterEdge a b → F.commonCount a b = 1
  link_connected : ∀ v a b, F.G.Adj v a → F.G.Adj v b → Relation.ReflTransGen (F.LinkAdj v) a b
  internal_degree : ∀ v, v ∉ Set.range F.outer → 5 ≤ F.G.degree v

/-- The marked 5-cycle has no chord. -/
def OuterInduced : Prop :=
  ∀ i j, F.G.Adj (F.outer i) (F.outer j) → j = i + 1 ∨ i = j + 1

instance : Decidable F.OuterInduced := by unfold OuterInduced; infer_instance

theorem linkAdj_symm {F : MarkedGraph5} {v x y : F.V} (h : F.LinkAdj v x y) : F.LinkAdj v y x :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- A certificate that a graph with a marked 5-cycle is a 5-candidate, all of whose components
are decidable (compare `MarkedGraph.isCandidate_of_certificate`). -/
theorem isCandidate_of_certificate (walk : List F.V) (rot : F.V → List F.V)
    (hwalk : chainB (fun a b => decide (F.G.Adj a b)) walk = true) (hcover : ∀ v, v ∈ walk)
    (hdeg : ∑ v, F.G.degree v + 16 = 6 * Fintype.card F.V)
    (hinner : ∀ a b, F.G.Adj a b → ¬ F.IsOuterEdge a b → F.commonCount a b = 2)
    (houter : ∀ a b, F.G.Adj a b → F.IsOuterEdge a b → F.commonCount a b = 1)
    (hrot : ∀ v, chainB (fun a b => decide (F.LinkAdj v a b)) (rot v) = true)
    (hrotcover : ∀ v a, F.G.Adj v a → a ∈ rot v)
    (hint : ∀ v, (∀ i, F.outer i ≠ v) → 5 ≤ F.G.degree v) : F.IsCandidate where
  connected := by
    have : Nonempty F.V := ⟨F.outer 0⟩
    exact connected_of_walk F.G walk hwalk hcover
  euler := by
    rw [F.G.sum_degrees_eq_twice_card_edges] at hdeg
    omega
  edge_inner := hinner
  edge_outer := houter
  link_connected := by
    intro v a b ha hb
    have hrv := hrot v
    have hca := hrotcover v a ha
    have hcb := hrotcover v b hb
    obtain ⟨x, l, hl⟩ : ∃ x l, rot v = x :: l := by
      cases h : rot v with
      | nil => rw [h] at hca; exact absurd hca (by simp)
      | cons x l => exact ⟨x, l, rfl⟩
    rw [hl] at hrv hca hcb
    have conv : ∀ c, c ∈ x :: l → Relation.ReflTransGen (F.LinkAdj v) x c := by
      intro c hc
      exact rtg_mono (fun p q hpq => by simpa using hpq) (rtg_of_chainB _ l x hrv c hc)
    exact (rtg_symm (fun _ _ => linkAdj_symm) (conv a hca)).trans (conv b hcb)
  internal_degree := fun v hv => hint v fun i hi => hv ⟨i, hi⟩

/-- The graph on `Fin n` with neighbour lists `L` and marked 5-cycle `o 0, …, o 4`. -/
@[reducible] def ofNbrs (n : ℕ) (L : List (List (Fin n))) (o : Fin 5 → Fin n)
    (hsymm : ∀ u v, nbrAdj L u v = true → nbrAdj L v u = true)
    (hirr : ∀ u, nbrAdj L u u = false)
    (hinj : ∀ i j, o i = o j → i = j)
    (hadj : ∀ i, nbrAdj L (o i) (o (i + 1)) = true) : MarkedGraph5 where
  V := Fin n
  G := nbrGraph L hsymm hirr
  outer := o
  outer_injective := hinj
  outer_adj := hadj

end MarkedGraph5

/-- No graph that can be obtained from the diamond is an annulus gluing. -/
theorem generated_not_iso_opD {C : MarkedGraph} (hC : Generated C) (F : MarkedGraph5) :
    ¬ (C ≃m opD F) :=
  fun h => opD_not_generated F (Generated.iso hC h)

/-! ### Identifying `opD F` with a graph on `Fin n` -/

/-- The position of an annulus vertex on the marked cycle of `opD F`. -/
def newDIndex : NewD → Fin 4
  | .u1 => 0
  | .u2 => 1
  | .u3 => 2
  | .u4 => 3

/-- The annulus vertex at a given position. -/
def newDOf (i : Fin 4) : NewD := ![NewD.u1, NewD.u2, NewD.u3, NewD.u4] i

/-- Vertex `x` of the core becomes vertex `x + 4`, and the annulus vertex `uⱼ` becomes vertex
`r + j - 1` (modulo four) of the outer cycle `0 1 2 3`. -/
def glueMap {m n : ℕ} (h : m + 4 = n) (r : Fin 4) : Fin m ⊕ NewD → Fin n
  | inl x => ⟨x.val + 4, by omega⟩
  | inr d => ⟨(r + newDIndex d).val, by have := (r + newDIndex d).isLt; omega⟩

/-- The inverse of `glueMap`. -/
def glueInv {m n : ℕ} (h : m + 4 = n) (r : Fin 4) (y : Fin n) : Fin m ⊕ NewD :=
  if h4 : 4 ≤ y.val then inl ⟨y.val - 4, by omega⟩
  else inr (newDOf (⟨y.val, by omega⟩ - r))

end Conjecture30
