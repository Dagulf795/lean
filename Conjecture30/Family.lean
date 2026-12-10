import Conjecture30.Seed
import Conjecture30.Candidate

/-!
# The infinite family and the refutation of Conjecture 30

`G 0 = M` and `G (k + 1) = opB (G k)`.  Every `G k` is a bichromatic-forbidding 4-candidate on
`19 + 4k` vertices that cannot be obtained from the diamond by Operations A, B, C.
-/

namespace Conjecture30

open MarkedGraph

/-- The infinite family: `G 0 = M` and `G (k + 1)` is obtained from `G k` by Operation B. -/
def G : ℕ → MarkedGraph
  | 0 => M
  | k + 1 => opB (G k)

/-- `G k` has `19 + 4k` vertices. -/
theorem G_card (k : ℕ) : Fintype.card (G k).V = 19 + 4 * k := by
  induction k with
  | zero => exact M_card
  | succ k ih =>
    show Fintype.card ((G k).V ⊕ Fin 4) = _
    rw [Fintype.card_sum, ih, Fintype.card_fin]
    omega

theorem G_isCandidate_and_outerInduced (k : ℕ) : (G k).IsCandidate ∧ (G k).OuterInduced := by
  induction k with
  | zero => exact ⟨M_isCandidate, M_outerInduced⟩
  | succ k ih => exact ⟨opB_isCandidate ih.1 ih.2, opB_outerInduced _⟩

/-- **Proposition 15, first half.**  Every `G k` is a 4-candidate. -/
theorem G_isCandidate (k : ℕ) : (G k).IsCandidate := (G_isCandidate_and_outerInduced k).1

/-- **Proposition 15, second half.**  Every `G k` is bichromatic-forbidding. -/
theorem G_bichromaticForbidding (k : ℕ) : (G k).BichromaticForbidding := by
  induction k with
  | zero => exact M_bichromaticForbidding
  | succ k ih => exact opB_bichromaticForbidding ih

/-- **Proposition 16.**  No `G k` can be obtained from the diamond by Operations A, B, C. -/
theorem G_not_generated (k : ℕ) : ¬ Generated (G k) := by
  induction k with
  | zero => exact M_not_generated
  | succ k ih => exact opB_not_generated ih

/-- **Conjecture 30** of Dvořák, Lidický and Mohar (arXiv:2504.08327): every bichromatic-forbidding
4-candidate can be obtained from the diamond by a sequence of the operations described in their
Lemmas 27, 28 and 29. -/
def Conjecture30Statement : Prop :=
  ∀ C : MarkedGraph, C.IsCandidate → C.BichromaticForbidding → Generated C

/-- **Conjecture 30 is false.** -/
theorem conjecture30_false : ¬ Conjecture30Statement :=
  fun h => M_not_generated (h M M_isCandidate M_bichromaticForbidding)

/-- **Theorem 2.**  For every `k` there is a bichromatic-forbidding 4-candidate on `19 + 4k`
vertices that cannot be obtained from the diamond by Operations A, B, C.  In particular
Conjecture 30 fails in infinitely many orders. -/
theorem infinitely_many_counterexamples (k : ℕ) :
    ∃ C : MarkedGraph, Fintype.card C.V = 19 + 4 * k ∧ C.IsCandidate ∧ C.BichromaticForbidding ∧
      ¬ Generated C :=
  ⟨G k, G_card k, G_isCandidate k, G_bichromaticForbidding k, G_not_generated k⟩

end Conjecture30
