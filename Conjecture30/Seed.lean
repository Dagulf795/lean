import Conjecture30.Certificate
import Conjecture30.Peeling

/-!
# The minimal counterexample `M`

`M` is the 19-vertex plane graph of Section 4 of the paper (index 5711 among the 4-candidates on
19 vertices in the enumeration of Dvořák, Lidický and Mohar).  We prove that it is a 4-candidate,
that it is bichromatic-forbidding, and that it cannot be obtained from the diamond.
-/

namespace Conjecture30

open MarkedGraph

/-- Neighbours of each vertex of `M`, listed along a path through its link (for a vertex not on
the outer cycle this is its rotation; for an outer vertex it runs from one outer neighbour to the
other). -/
def M.nbrs : List (List (Fin 19)) :=
  [[1, 14, 18, 17, 3],
   [2, 15, 14, 0],
   [3, 16, 15, 1],
   [0, 17, 16, 2],
   [12, 13, 8, 6, 5],
   [12, 4, 6, 9, 16],
   [4, 8, 7, 9, 5],
   [6, 8, 10, 11, 9],
   [13, 10, 7, 6, 4],
   [16, 5, 6, 7, 11],
   [13, 15, 11, 7, 8],
   [15, 16, 9, 7, 10],
   [4, 5, 16, 17, 18, 13],
   [10, 8, 4, 12, 18, 14, 15],
   [13, 18, 0, 1, 15],
   [11, 10, 13, 14, 1, 2, 16],
   [12, 5, 9, 11, 15, 2, 3, 17],
   [0, 18, 12, 16, 3],
   [0, 14, 13, 12, 17]]

/-- A walk through all vertices of `M`. -/
def M.walk : List (Fin 19) :=
  [0, 1, 2, 3, 17, 18, 14, 13, 10, 15, 11, 16, 12, 4, 8, 7, 6, 9, 5, 9, 6, 7, 8, 4, 12, 16, 11,
   15, 10, 13, 14, 18, 17, 3, 2, 1, 0]

/-- The forcing chain of Proposition 8: along this vertex order no bichromatic precolouring of
the outer cycle extends. -/
def M.order : List (Fin 19) := [17, 16, 15, 14, 18, 12, 13]

/-- The minimal counterexample `M`, with outer cycle `0 1 2 3`. -/
@[reducible] def M : MarkedGraph :=
  ofNbrs 19 M.nbrs ![0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- **Proposition 7.**  `M` is a 4-candidate. -/
theorem M_isCandidate : M.IsCandidate :=
  M.isCandidate_of_certificate M.walk (fun v => M.nbrs.getD v.val [])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The outer cycle of `M` is induced. -/
theorem M_outerInduced : M.OuterInduced := by decide +kernel

/-- **Proposition 8.**  `M` is bichromatic-forbidding. -/
theorem M_bichromaticForbidding : M.BichromaticForbidding :=
  M.bichromaticForbidding_of_noExt M.order (by decide +kernel)

/-- The outer vertices of `M` have degrees `5, 4, 4, 4`. -/
theorem M_hasSignature : M.HasSignature4445 := ⟨0, by decide +kernel, by decide +kernel⟩

/-- **Corollary 10.**  `M` cannot be obtained from the diamond by Operations A, B, C. -/
theorem M_not_generated : ¬ Generated M := not_generated_of_signature M_hasSignature

theorem M_card : Fintype.card M.V = 19 := Fintype.card_fin 19

end Conjecture30
