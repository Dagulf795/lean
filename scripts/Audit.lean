import Conjecture30

/-!
Prints the axioms used by the main results.  Run with

    lake env lean scripts/Audit.lean

Every line should read `[propext, Classical.choice, Quot.sound]`.
-/

open Conjecture30

#print axioms conjecture30_false
#print axioms infinitely_many_counterexamples
#print axioms not_generated_of_signature
#print axioms StrictGenerated.card_eq
#print axioms StrictGenerated.card_ne
#print axioms M_isCandidate
#print axioms M_bichromaticForbidding
#print axioms M_bichromaticForbidding'
#print axioms M_not_generated
#print axioms opD_bichromaticForbidding_iff
#print axioms opD_not_generated
#print axioms K_pairedForbidding
#print axioms opD_K_iso_M
#print axioms opB_isCandidate
#print axioms opB_bichromaticForbidding
#print axioms opB_not_generated
#print axioms Census.counterexamples_spec
#print axioms Census.structure_theorem
#print axioms generated_not_iso_opD
#print axioms diamond_isCandidate
#print axioms G16_isCandidate
#print axioms G16_bichromaticForbidding
#print axioms G19a_isCandidate
#print axioms G19a_bichromaticForbidding
#print axioms G19b_isCandidate
#print axioms G19b_bichromaticForbidding
#print axioms G19a_not_iso_G19b
#print axioms examples_generated
#print axioms glued_isCandidate
#print axioms opD_isCandidate
#print axioms opD_gluing
#print axioms opD_of_core
#print axioms opA_isCandidate
#print axioms opC_opA_isCandidate
#print axioms MarkedGraph.Iso.isCandidate
#print axioms InFamily.isCandidate
#print axioms InFamily.generated
#print axioms conjecture30Family_false
#print axioms inFamily_card_realised
#print axioms inFamily_card_iff
#print axioms Census.structure_theorem_core
#print axioms isCandidate_of_opD_isCandidate
#print axioms opD_isCandidate_iff
#print axioms MarkedGraph.IsDisk.exists_opD_iso
#print axioms exists_opD_of_signature
#print axioms candidate_signature_iff
#print axioms signature_iff_core
#print axioms counterexample_of_signature
#print axioms G_succ_not_iso_opD
