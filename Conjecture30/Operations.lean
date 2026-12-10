import Conjecture30.Basic

/-!
# The diamond and the three operations of Dvořák, Lidický and Mohar

* `diamond` : the 4-cycle with one chord;
* `opA` : the construction of Lemma 27 (adds 12 vertices);
* `opB` : the construction of Lemma 28 (adds 4 vertices);
* `opC` : the construction of Lemma 29 (adds 3 vertices);
* `Generated` : the class of marked graphs obtained from the diamond by these constructions.

The constructions are defined for *arbitrary* marked graphs, with no planarity, candidate,
inducedness or degree side conditions.  The class `Generated` therefore contains every graph that
can be obtained from the diamond under any reading of Conjecture 30, and proving that a graph is
*not* in `Generated` refutes the conjecture under every such reading.
-/

open Finset Sum

namespace Conjecture30

/-! ### Gluing a graph onto another along an attaching relation -/

section Glue

variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (att : W → V → Prop)

/-- The graph on `V ⊕ W` consisting of `G`, `H`, and an edge between `inr n` and `inl a`
whenever `att n a`. -/
def glue : SimpleGraph (V ⊕ W) where
  Adj x y :=
    match x, y with
    | inl a, inl b => G.Adj a b
    | inl a, inr n => att n a
    | inr n, inl a => att n a
    | inr n, inr m => H.Adj n m
  symm := ⟨by
    rintro (a | n) (b | m) h
    · exact G.symm.symm _ _ h
    · exact h
    · exact h
    · exact H.symm.symm _ _ h⟩
  loopless := ⟨by
    rintro (a | n) h
    · exact G.irrefl h
    · exact H.irrefl h⟩

@[simp] theorem glue_inl_inl {a b : V} : (glue G H att).Adj (inl a) (inl b) ↔ G.Adj a b := Iff.rfl
@[simp] theorem glue_inl_inr {a : V} {n : W} : (glue G H att).Adj (inl a) (inr n) ↔ att n a :=
  Iff.rfl
@[simp] theorem glue_inr_inl {a : V} {n : W} : (glue G H att).Adj (inr n) (inl a) ↔ att n a :=
  Iff.rfl
@[simp] theorem glue_inr_inr {n m : W} : (glue G H att).Adj (inr n) (inr m) ↔ H.Adj n m := Iff.rfl

instance [DecidableRel G.Adj] [DecidableRel H.Adj] [∀ n a, Decidable (att n a)] :
    DecidableRel (glue G H att).Adj
  | inl a, inl b => inferInstanceAs (Decidable (G.Adj a b))
  | inl a, inr n => inferInstanceAs (Decidable (att n a))
  | inr n, inl a => inferInstanceAs (Decidable (att n a))
  | inr n, inr m => inferInstanceAs (Decidable (H.Adj n m))

variable [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
  [∀ n a, Decidable (att n a)]

theorem glue_degree_inl (a : V) :
    (glue G H att).degree (inl a) = G.degree a + (univ.filter fun n => att n a).card := by
  rw [degree_eq_card_filter, card_filter_sum, degree_eq_card_filter]
  simp

theorem glue_degree_inr (n : W) :
    (glue G H att).degree (inr n) = (univ.filter fun a => att n a).card + H.degree n := by
  rw [degree_eq_card_filter, card_filter_sum, degree_eq_card_filter]
  simp

end Glue

/-! ### Deleting one edge -/

section DelEdge

variable {V : Type*} (G : SimpleGraph V) (p q : V)

/-- The graph `G` with the edge `pq` removed. -/
def delEdge : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬ ((a = p ∧ b = q) ∨ (a = q ∧ b = p))
  symm := ⟨fun a b h => ⟨h.1.symm, fun h' => h.2 (by tauto)⟩⟩
  loopless := ⟨fun a h => G.irrefl h.1⟩

theorem delEdge_adj {a b : V} :
    (delEdge G p q).Adj a b ↔ G.Adj a b ∧ ¬ ((a = p ∧ b = q) ∨ (a = q ∧ b = p)) := Iff.rfl

instance [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (delEdge G p q).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj a b ∧ ¬ ((a = p ∧ b = q) ∨ (a = q ∧ b = p))))

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem delEdge_degree_left (h : G.Adj p q) : (delEdge G p q).degree p + 1 = G.degree p := by
  rw [degree_eq_card_filter, degree_eq_card_filter]
  have hne : p ≠ q := G.ne_of_adj h
  have : (univ.filter fun w => (delEdge G p q).Adj p w) = (univ.filter fun w => G.Adj p w).erase q := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    rw [delEdge_adj]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun hw => h2 (Or.inl ⟨rfl, hw⟩), h1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      rintro (⟨-, hw⟩ | ⟨hpq, -⟩)
      · exact h1 hw
      · exact hne hpq
  rw [this, card_erase_of_mem (by simpa using h)]
  have : 0 < (univ.filter fun w => G.Adj p w).card := card_pos.mpr ⟨q, by simpa using h⟩
  omega

theorem delEdge_degree_right (h : G.Adj p q) : (delEdge G p q).degree q + 1 = G.degree q := by
  rw [degree_eq_card_filter, degree_eq_card_filter]
  have hne : p ≠ q := G.ne_of_adj h
  have : (univ.filter fun w => (delEdge G p q).Adj q w) = (univ.filter fun w => G.Adj q w).erase p := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    rw [delEdge_adj]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun hw => h2 (Or.inr ⟨rfl, hw⟩), h1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      rintro (⟨hqp, -⟩ | ⟨-, hw⟩)
      · exact hne hqp.symm
      · exact h1 hw
  rw [this, card_erase_of_mem (by simpa using h.symm)]
  have : 0 < (univ.filter fun w => G.Adj q w).card := card_pos.mpr ⟨p, by simpa using h.symm⟩
  omega

theorem delEdge_degree_of_ne {a : V} (hp : a ≠ p) (hq : a ≠ q) :
    (delEdge G p q).degree a = G.degree a := by
  rw [degree_eq_card_filter, degree_eq_card_filter]
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and]
  rw [delEdge_adj]
  constructor
  · exact fun h => h.1
  · refine fun h => ⟨h, ?_⟩
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact hp h
    · exact hq h

end DelEdge

/-! ### The diamond -/

/-- The underlying graph of the diamond: the 4-cycle `0 1 2 3` together with the chord `02`. -/
def diamondGraph : SimpleGraph (Fin 4) where
  Adj i j := j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel diamondGraph.Adj := fun i j =>
  inferInstanceAs (Decidable (j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)))

/-- The *diamond*: the 4-cycle `0 1 2 3` (the marked cycle) together with the chord `02`. -/
@[reducible] def diamond : MarkedGraph where
  V := Fin 4
  G := diamondGraph
  outer := id
  outer_injective := Function.injective_id
  outer_adj := fun _ => Or.inl rfl

/-! ### Operation B (Lemma 28) -/

section OpB

/-- The 4-cycle on `Fin 4`. -/
def cycle4 : SimpleGraph (Fin 4) where
  Adj i j := j = i + 1 ∨ i = j + 1
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel cycle4.Adj := fun i j => inferInstanceAs (Decidable (j = i + 1 ∨ i = j + 1))

variable (C : MarkedGraph)

/-- Attaching relation of Operation B: the new vertex `uᵢ` is joined to `vᵢ` and `vᵢ₊₁`. -/
def attB (i : Fin 4) (a : C.V) : Prop := a = C.outer i ∨ a = C.outer (i + 1)

instance (i : Fin 4) (a : C.V) : Decidable (attB C i a) := by unfold attB; infer_instance

/-- **Operation B** (Lemma 28 of Dvořák–Lidický–Mohar).  Add a new 4-cycle `u₁u₂u₃u₄`, which
becomes the marked cycle, and the edges `uᵢvᵢ`, `uᵢvᵢ₊₁`, where `v₁v₂v₃v₄` is the old marked
cycle. -/
@[reducible] def opB : MarkedGraph where
  V := C.V ⊕ Fin 4
  G := glue C.G cycle4 (attB C)
  outer := inr
  outer_injective := inr_injective
  outer_adj := fun _ => Or.inl rfl

end OpB

/-! ### Operation A (Lemma 27) -/

section OpA

/-- The twelve new vertices of Operation A: the 8-cycle `x₁y₁x₂y₂x₃y₃x₄y₄` and the new outer
cycle `u₁u₂u₃u₄`. -/
inductive NewA
  | x (i : Fin 4)
  | y (i : Fin 4)
  | u (i : Fin 4)
  deriving DecidableEq, Fintype

/-- Adjacency among the twelve new vertices of Operation A: the 8-cycle `x₁y₁…x₄y₄`
(`xᵢ ~ yᵢ₋₁, yᵢ`), the 4-cycle `u₁u₂u₃u₄`, and the edges `uᵢyᵢ₋₁`, `uᵢxᵢ`, `uᵢyᵢ`. -/
def ringAdj : NewA → NewA → Bool
  | .x i, .y j => j == i || j + 1 == i
  | .y j, .x i => j == i || j + 1 == i
  | .x i, .u j => i == j
  | .u j, .x i => i == j
  | .y i, .u j => j == i || j == i + 1
  | .u j, .y i => j == i || j == i + 1
  | .u i, .u j => j == i + 1 || i == j + 1
  | _, _ => false

/-- The graph on the twelve new vertices of Operation A. -/
def ringA : SimpleGraph NewA where
  Adj a b := ringAdj a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel ringA.Adj := fun a b => inferInstanceAs (Decidable (ringAdj a b = true))

variable (C : MarkedGraph)

/-- Attaching relation of Operation A: `xᵢ` is joined to `vᵢ` and `vᵢ₊₁`, and `yᵢ` to `vᵢ₊₁`
(equivalently, `vᵢ` is joined to `xᵢ`, `xᵢ₋₁` and `yᵢ₋₁`). -/
def attA : NewA → C.V → Prop
  | .x i, a => a = C.outer i ∨ a = C.outer (i + 1)
  | .y i, a => a = C.outer (i + 1)
  | .u _, _ => False

instance (n : NewA) (a : C.V) : Decidable (attA C n a) := by
  cases n <;> unfold attA <;> infer_instance

/-- **Operation A** (Lemma 27 of Dvořák–Lidický–Mohar).  Add the 8-cycle `x₁y₁…x₄y₄` with the
edges `vᵢxᵢ`, `vᵢxᵢ₋₁`, `vᵢyᵢ₋₁`, then a new 4-cycle `u₁u₂u₃u₄`, which becomes the marked cycle,
with the edges `uᵢyᵢ₋₁`, `uᵢxᵢ`, `uᵢyᵢ`. -/
@[reducible] def opA : MarkedGraph where
  V := C.V ⊕ NewA
  G := glue C.G ringA (attA C)
  outer := fun i => inr (.u i)
  outer_injective := fun i j h => by simpa using h
  outer_adj := fun i => by
    show ringAdj (.u i) (.u (i + 1)) = true
    simp [ringAdj]

end OpA

/-! ### Operation C (Lemma 29) -/

section OpC

/-- The three new vertices `u₂, u₃, u₄` of Operation C. -/
inductive NewC
  | u2 | u3 | u4
  deriving DecidableEq

instance : Fintype NewC := ⟨{.u2, .u3, .u4}, fun n => by cases n <;> simp⟩

/-- The path `u₂u₃u₄`. -/
def pathAdj : NewC → NewC → Bool
  | .u2, .u3 => true
  | .u3, .u2 => true
  | .u3, .u4 => true
  | .u4, .u3 => true
  | _, _ => false

/-- The path `u₂u₃u₄` as a graph. -/
def path3 : SimpleGraph NewC where
  Adj a b := pathAdj a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel path3.Adj := fun a b => inferInstanceAs (Decidable (pathAdj a b = true))

variable (C : MarkedGraph) (u : C.V)

/-- Attaching relation of Operation C: `u₂ ~ u₁, v₂, v₃`; `u₃ ~ v₃, v₄`; `u₄ ~ v₄, v₁, u₁`, where
`v₁v₂v₃v₄ = outer 0, …, outer 3` is the old marked cycle and `u₁ = u`. -/
def attC : NewC → C.V → Prop
  | .u2, a => a = u ∨ a = C.outer 1 ∨ a = C.outer 2
  | .u3, a => a = C.outer 2 ∨ a = C.outer 3
  | .u4, a => a = C.outer 3 ∨ a = C.outer 0 ∨ a = u

instance (n : NewC) (a : C.V) : Decidable (attC C u n a) := by
  cases n <;> unfold attC <;> infer_instance

/-- The marked cycle `u₁u₂u₃u₄` of the output of Operation C. -/
def outerC : Fin 4 → C.V ⊕ NewC := ![inl u, inr .u2, inr .u3, inr .u4]

/-- **Operation C** (Lemma 29 of Dvořák–Lidický–Mohar).  Here `u = u₁` is the third vertex of the
triangle on the edge `v₁v₂` of the marked cycle `v₁v₂v₃v₄`.  Delete the edge `v₁v₂`, add new
vertices `u₂, u₃, u₄` so that `u₁u₂u₃u₄` is a 4-cycle (the new marked cycle), and add the edges
`uᵢvᵢ`, `uᵢvᵢ₊₁` for `i ∈ {2, 3, 4}` (with `v₅ = v₁`). -/
@[reducible] def opC : MarkedGraph where
  V := C.V ⊕ NewC
  G := glue (delEdge C.G (C.outer 0) (C.outer 1)) path3 (attC C u)
  outer := outerC C u
  outer_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [outerC] at h ⊢
  outer_adj := by
    intro i
    fin_cases i
    · show attC C u .u2 u
      exact Or.inl rfl
    · show pathAdj .u2 .u3 = true
      rfl
    · show pathAdj .u3 .u4 = true
      rfl
    · show attC C u .u4 u
      exact Or.inr (Or.inr rfl)

end OpC

/-! ### The generated class -/

open MarkedGraph in
/-- The class of marked graphs obtained from the diamond by a sequence of Operations A, B, C.

The class is closed under isomorphism of marked graphs, which includes relabelling the marked
cycle by a rotation or reflection; hence the operations may be applied with any labelling
`v₁v₂v₃v₄` of the marked cycle.  For Operation C we only require that `u₁` is a common neighbour
of `v₁` and `v₂` that does not lie on the marked cycle.  In a 4-candidate with induced outer
cycle, the third vertex of the inner triangular face on `v₁v₂` has these properties, so this class
contains every graph obtainable in the sense of Conjecture 30 — whether or not the intermediate
graphs are required to be 4-candidates. -/
inductive Generated : MarkedGraph → Prop
  | diamond : Generated diamond
  | iso {C D : MarkedGraph} : Generated C → C ≃m D → Generated D
  | opA {C : MarkedGraph} : Generated C → Generated (opA C)
  | opB {C : MarkedGraph} : Generated C → Generated (opB C)
  | opC {C : MarkedGraph} (u : C.V) : Generated C → C.G.Adj u (C.outer 0) →
      C.G.Adj u (C.outer 1) → u ∉ Set.range C.outer → Generated (opC C u)

end Conjecture30
