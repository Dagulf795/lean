import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Basic definitions

We work with finite simple graphs carrying a marked 4-cycle (the boundary of the outer face).
All notions used in Conjecture 30 of Dvořák, Lidický and Mohar, *On a conjecture concerning
4-coloring of graphs with one crossing* (arXiv:2504.08327) are expressed for such objects:

* `MarkedGraph` : a finite simple graph with a marked 4-cycle `outer 0, …, outer 3`;
* `MarkedGraph.Iso` (`C ≃m D`) : isomorphism of marked graphs, where the marked cycle may be
  rotated and reflected (the outer face of a plane graph has no preferred starting vertex or
  orientation);
* `MarkedGraph.BichromaticForbidding` : no proper 4-colouring `φ` has `φ(x₁) = φ(x₃)` and
  `φ(x₂) = φ(x₄)` on the marked cycle;
* `MarkedGraph.IsDisk` : the triangles of the graph form a triangulated disc whose boundary is
  the marked cycle;
* `MarkedGraph.IsCandidate` : a 4-candidate in the sense of Dvořák–Lidický–Mohar.
-/

open Finset

namespace Conjecture30

/-- A finite simple graph together with a marked 4-cycle `outer 0, outer 1, outer 2, outer 3`. -/
structure MarkedGraph where
  /-- The vertex type. -/
  V : Type
  [instFintype : Fintype V]
  [instDecEq : DecidableEq V]
  /-- The underlying simple graph. -/
  G : SimpleGraph V
  [instDecAdj : DecidableRel G.Adj]
  /-- The four vertices of the marked cycle, in cyclic order. -/
  outer : Fin 4 → V
  outer_injective : Function.Injective outer
  outer_adj : ∀ i, G.Adj (outer i) (outer (i + 1))

attribute [instance] MarkedGraph.instFintype MarkedGraph.instDecEq MarkedGraph.instDecAdj

/-! ### The dihedral relabellings of `Fin 4` -/

/-- The eight symmetries of a 4-cycle: `i ↦ k + i` (rotations, `s = false`) and `i ↦ k - i`
(reflections, `s = true`). -/
def dih (s : Bool) (k i : Fin 4) : Fin 4 := if s then k - i else k + i

theorem dih_surjective : ∀ (s : Bool) (k j : Fin 4), ∃ i, dih s k i = j := by decide

theorem dih_injective : ∀ (s : Bool) (k i j : Fin 4), dih s k i = dih s k j → i = j := by decide

theorem dih_comp : ∀ (s : Bool) (k : Fin 4) (s' : Bool) (k' : Fin 4),
    ∃ (s'' : Bool) (k'' : Fin 4), ∀ i, dih s' k' (dih s k i) = dih s'' k'' i := by decide

/-- Every index `j` together with its successor is the image of a consecutive pair, in one of the
two possible orders. -/
theorem dih_pair : ∀ (s : Bool) (k j : Fin 4),
    ∃ i, (dih s k i = j ∧ dih s k (i + 1) = j + 1) ∨ (dih s k (i + 1) = j ∧ dih s k i = j + 1) := by
  decide

namespace MarkedGraph

variable (C D E : MarkedGraph)

/-- The degree of the `i`-th vertex of the marked cycle. -/
def outerDeg (i : Fin 4) : ℕ := C.G.degree (C.outer i)

/-- The marked cycle is an induced cycle: it has no chord. -/
def OuterInduced : Prop :=
  ¬ C.G.Adj (C.outer 0) (C.outer 2) ∧ ¬ C.G.Adj (C.outer 1) (C.outer 3)

instance : Decidable C.OuterInduced := by unfold OuterInduced; infer_instance

theorem outer_adj' (i : Fin 4) : C.G.Adj (C.outer (i + 1)) (C.outer i) := (C.outer_adj i).symm

theorem outer_ne {i j : Fin 4} (h : i ≠ j) : C.outer i ≠ C.outer j :=
  fun e => h (C.outer_injective e)

/-! ### Isomorphism of marked graphs -/

/-- Two marked graphs are isomorphic if there is a graph isomorphism carrying the marked cycle
of one onto the marked cycle of the other, up to a rotation or a reflection of the cycle. -/
def Iso : Prop :=
  ∃ (e : C.G ≃g D.G) (s : Bool) (k : Fin 4), ∀ i, e (C.outer i) = D.outer (dih s k i)

@[inherit_doc] scoped infix:50 " ≃m " => MarkedGraph.Iso

variable {C D E}

theorem Iso.refl (C : MarkedGraph) : C ≃m C :=
  ⟨SimpleGraph.Iso.refl, false, 0, fun i => by simp [dih]⟩

theorem Iso.trans (h₁ : C ≃m D) (h₂ : D ≃m E) : C ≃m E := by
  obtain ⟨e, s, k, he⟩ := h₁
  obtain ⟨f, s', k', hf⟩ := h₂
  obtain ⟨s'', k'', h⟩ := dih_comp s k s' k'
  exact ⟨e.trans f, s'', k'', fun i => by
    rw [← h i, ← hf, ← he]; rfl⟩

theorem Iso.card_eq (h : C ≃m D) : Fintype.card C.V = Fintype.card D.V := by
  obtain ⟨e, -⟩ := h
  exact Fintype.card_congr e.toEquiv

/-- Data extracted from an isomorphism of marked graphs. -/
theorem Iso.exists_outerDeg (h : C ≃m D) :
    ∃ σ : Fin 4 → Fin 4, Function.Bijective σ ∧ ∀ i, D.outerDeg (σ i) = C.outerDeg i := by
  obtain ⟨e, s, k, he⟩ := h
  refine ⟨dih s k, ⟨fun i j => dih_injective s k i j, dih_surjective s k⟩, fun i => ?_⟩
  unfold outerDeg
  rw [← he, e.degree_eq]

/-! ### Colourings -/

variable (C)

/-- A marked graph is *bichromatic-forbidding* if it has no proper 4-colouring `φ` with
`φ(x₁) = φ(x₃)` and `φ(x₂) = φ(x₄)`, where `x₁x₂x₃x₄` is the marked cycle. -/
def BichromaticForbidding : Prop :=
  ∀ c : C.G.Coloring (Fin 4), ¬ (c (C.outer 0) = c (C.outer 2) ∧ c (C.outer 1) = c (C.outer 3))

/-! ### Triangulated discs and candidates -/

/-- `{a, b}` is one of the four edges of the marked cycle. -/
def IsOuterEdge (a b : C.V) : Prop :=
  ∃ i, (a = C.outer i ∧ b = C.outer (i + 1)) ∨ (b = C.outer i ∧ a = C.outer (i + 1))

instance (a b : C.V) : Decidable (C.IsOuterEdge a b) := by unfold IsOuterEdge; infer_instance

/-- The number of common neighbours of `a` and `b`, i.e. the number of triangles of the graph
containing the edge `ab`. -/
def commonCount (a b : C.V) : ℕ := (univ.filter fun x => C.G.Adj a x ∧ C.G.Adj b x).card

/-- Adjacency in the link of `v`: `x` and `y` are adjacent neighbours of `v`. -/
def LinkAdj (v x y : C.V) : Prop := C.G.Adj x y ∧ C.G.Adj v x ∧ C.G.Adj v y

/-- `IsDisk C` says that the clique complex of `C.G` (vertices, edges and *all* triangles of the
graph) is a triangulated closed disc whose boundary is the marked 4-cycle:

* the graph is connected;
* every edge lies in exactly two triangles, except the four edges of the marked cycle, which lie
  in exactly one (so the complex is a pseudo-surface with boundary the marked cycle);
* the link of every vertex is connected (no pinch points, so the complex is a surface);
* `|E| = 3|V| - 7`.  Since every triangle has three edges, the previous conditions give
  `3 · #triangles = 2|E| - 4`, so this is equivalent to Euler characteristic
  `|V| - |E| + #triangles = 1`; a connected compact surface with one boundary circle and Euler
  characteristic `1` is a disc.

Equivalently: `C.G` is a plane graph whose outer face is bounded by the marked 4-cycle, all of
whose other faces are triangles, and in which every triangle bounds a face. -/
structure IsDisk : Prop where
  connected : C.G.Connected
  euler : C.G.edgeFinset.card + 7 = 3 * Fintype.card C.V
  edge_inner : ∀ a b, C.G.Adj a b → ¬ C.IsOuterEdge a b → C.commonCount a b = 2
  edge_outer : ∀ a b, C.G.Adj a b → C.IsOuterEdge a b → C.commonCount a b = 1
  link_connected : ∀ v a b, C.G.Adj v a → C.G.Adj v b → Relation.ReflTransGen (C.LinkAdj v) a b

/-- A *4-candidate* in the sense of Dvořák, Lidický and Mohar: a plane graph whose outer face is
bounded by a 4-cycle, all of whose other faces are triangles, in which every triangle bounds a
face and every internal vertex has degree at least five. -/
structure IsCandidate : Prop extends C.IsDisk where
  internal_degree : ∀ v, v ∉ Set.range C.outer → 5 ≤ C.G.degree v

end MarkedGraph

/-! ### Counting in sum types -/

theorem card_filter_sum {α β : Type*} [Fintype α] [Fintype β] (p : α ⊕ β → Prop)
    [DecidablePred p] :
    (univ.filter p).card = (univ.filter fun a => p (Sum.inl a)).card
      + (univ.filter fun b => p (Sum.inr b)).card := by
  simp only [Finset.card_filter, Fintype.sum_sum_type]

theorem degree_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : G.degree v = (univ.filter fun w => G.Adj v w).card := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]

end Conjecture30
