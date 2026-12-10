import Conjecture30.Generating
import Conjecture30.Cores

/-!
# Theorem 3 in terms of cores

A *core* (`MarkedGraph5.IsCore`) is a 5-candidate with induced outer cycle `v₁…v₅` in which `v₃`
has degree at least four and which has no paired colouring.

* `opD_of_core` (in `Gluing.lean`): the annulus glued onto any core is a bichromatic-forbidding
  4-candidate that cannot be obtained from the diamond;
* `four_le_degree_of_opD_isCandidate` : the degree condition is necessary;
* `Census.structure_theorem_core` : each of the 39 counterexamples on at most 21 vertices is the
  annulus glued onto a core.
-/

open Finset Sum

namespace Conjecture30

open MarkedGraph

/-- If the annulus glued onto `F` is a 4-candidate, then `v₃` has degree at least four in `F`: it
is an internal vertex of the glued graph, and it gains only the neighbour `u₂`. -/
theorem four_le_degree_of_opD_isCandidate {F : MarkedGraph5} (h : (opD F).IsCandidate) :
    4 ≤ F.G.degree (F.outer 2) := by
  have h5 : 5 ≤ (opD F).G.degree (inl (F.outer 2)) := by
    refine h.internal_degree _ ?_
    rintro ⟨i, hi⟩
    fin_cases i <;> exact Sum.inr_ne_inl hi
  have hdeg : (opD F).G.degree (inl (F.outer 2))
      = F.G.degree (F.outer 2) + (univ.filter fun n => attD F n (F.outer 2)).card :=
    glue_degree_inl _ _ _ _
  have hcard : (univ.filter fun n => attD F n (F.outer 2)).card = 1 :=
    (card_filter_congr' fun n => att_boundary F.outer_injective (attD_iff F) n 2).trans
      (by decide)
  omega

namespace Census

/-- **Theorem 3, in terms of cores.**  Each of the 39 counterexamples on at most 21 vertices is
the annulus glued onto a core. -/
theorem structure_theorem_core :
    ∀ C ∈ counterexamples, ∃ F : MarkedGraph5, F.IsCore ∧ (opD F ≃m C) := by
  intro C hC
  obtain ⟨F, hF, hind, hpaired, hiso⟩ := structure_theorem C hC
  have hcand : (opD F).IsCandidate := hiso.symm.isCandidate (counterexamples_spec C hC).1
  exact ⟨F, ⟨hF, hind, four_le_degree_of_opD_isCandidate hcand, hpaired⟩, hiso⟩

end Census

end Conjecture30
