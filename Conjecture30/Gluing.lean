import Conjecture30.Gadget

/-!
# Lemma 14 (gluing the annulus) and Lemma 27 (Operation A), structural parts

Two applications of `glued_isCandidate`:

* `opD_isCandidate` : **Lemma 14**.  If `F` is a 5-candidate whose outer cycle `v₁…v₅` is induced
  and `v₃` has degree at least four, then the graph `opD F` obtained by gluing the annulus onto
  `F` is a 4-candidate (`opD_gluing` collects the three assertions of the lemma).
* `opD_of_core` : hence the annulus glued onto a core (such an `F` without paired colouring) is a
  bichromatic-forbidding 4-candidate that cannot be obtained from the diamond: every core gives a
  counterexample to Conjecture 30.
* `opA_isCandidate` : Operation A maps 4-candidates with induced outer cycle to 4-candidates.
-/

open Finset Sum

namespace Conjecture30

open MarkedGraph

/-! ### The annulus -/

/-- The attaching table of the annulus: `u₁ ~ v₄, v₅`; `u₂ ~ v₂, v₃, v₄`; `u₃ ~ v₁, v₂`;
`u₄ ~ v₁, v₅`. -/
def annIdx : NewD → Fin 5 → Bool
  | .u1, j => j == 3 || j == 4
  | .u2, j => j == 1 || j == 2 || j == 3
  | .u3, j => j == 0 || j == 1
  | .u4, j => j == 0 || j == 4

theorem attD_iff (F : MarkedGraph5) (n : NewD) (a : F.V) :
    attD F n a ↔ ∃ j, annIdx n j = true ∧ a = F.outer j := by
  cases n <;> simp [attD, annIdx, or_and_right, exists_or, or_assoc]

/-- The annulus satisfies the conditions of `glued_isCandidate`, for a base whose boundary
vertices have degrees at least `3, 3, 4, 3, 3`. -/
theorem annulus_good :
    GoodGadget cycleDAdj annIdx ![NewD.u1, NewD.u2, NewD.u3, NewD.u4]
      (fun i : Fin 5 => if i = 2 then 4 else 3) 5 where
  conn := by decide +kernel
  euler := by decide +kernel
  base_edge := by decide +kernel
  cross_edge := by decide +kernel
  new_edge := by decide +kernel
  base_link := by decide +kernel
  new_link := by decide +kernel
  base_degree := by decide +kernel
  new_degree := by decide +kernel

/-- **Lemma 14 (gluing).**  Let `F` be a 5-candidate whose outer cycle `v₁v₂v₃v₄v₅` is induced,
and suppose that `v₃` has degree at least four.  Then the graph obtained by gluing the annulus
onto `F` is a 4-candidate. -/
theorem opD_isCandidate {F : MarkedGraph5} (h : F.IsCandidate) (hind : F.OuterInduced)
    (h3 : 4 ≤ F.G.degree (F.outer 2)) : (opD F).IsCandidate :=
  glued_isCandidate (G := F.G) (H := cycleD) (att := attD F) _ _ _ (h.isBase hind h3)
    annulus_good (fun _ _ => Iff.rfl) (attD_iff F) (by intro i; fin_cases i <;> rfl)

/-- **Lemma 14**, all three assertions: the annulus glued onto such an `F` is a 4-candidate, its
outer vertices have degrees `4, 5, 4, 4`, and it is bichromatic-forbidding if and only if `F` has
no proper 4-colouring that is paired on its outer cycle. -/
theorem opD_gluing {F : MarkedGraph5} (h : F.IsCandidate) (hind : F.OuterInduced)
    (h3 : 4 ≤ F.G.degree (F.outer 2)) :
    (opD F).IsCandidate ∧
      ((opD F).outerDeg 0 = 4 ∧ (opD F).outerDeg 1 = 5 ∧ (opD F).outerDeg 2 = 4 ∧
        (opD F).outerDeg 3 = 4) ∧
      ((opD F).BichromaticForbidding ↔ F.PairedForbidding) :=
  ⟨opD_isCandidate h hind h3,
    ⟨opD_outerDeg_zero F, opD_outerDeg_one F, opD_outerDeg_two F, opD_outerDeg_three F⟩,
    opD_bichromaticForbidding_iff F⟩

namespace MarkedGraph5

/-- A *core*: a 5-candidate with induced outer cycle `v₁…v₅` in which `v₃` has degree at least
four and which has no proper 4-colouring `φ` with `φ(v₁) = φ(v₄)` and `φ(v₂) = φ(v₅)`. -/
structure IsCore (F : MarkedGraph5) : Prop where
  candidate : F.IsCandidate
  induced : F.OuterInduced
  degree : 4 ≤ F.G.degree (F.outer 2)
  paired : F.PairedForbidding

end MarkedGraph5

/-- **Every core gives a counterexample.**  The annulus glued onto a core is a
bichromatic-forbidding 4-candidate that cannot be obtained from the diamond by Operations A, B,
C (Lemmas 11 and 14 and the signature obstruction). -/
theorem opD_of_core {F : MarkedGraph5} (h : F.IsCore) :
    (opD F).IsCandidate ∧ (opD F).BichromaticForbidding ∧ ¬ Generated (opD F) :=
  ⟨opD_isCandidate h.candidate h.induced h.degree, (opD_bichromaticForbidding_iff F).2 h.paired,
    opD_not_generated F⟩

/-! ### Operation A -/

/-- The attaching table of Operation A: `xᵢ ~ vᵢ, vᵢ₊₁` and `yᵢ ~ vᵢ₊₁`. -/
def attAIdx : NewA → Fin 4 → Bool
  | .x i, j => j == i || j == i + 1
  | .y i, j => j == i + 1
  | .u _, _ => false

theorem attA_iff (C : MarkedGraph) (n : NewA) (a : C.V) :
    attA C n a ↔ ∃ j, attAIdx n j = true ∧ a = C.outer j := by
  cases n <;> simp [attA, attAIdx, or_and_right, exists_or]

/-- The ring of Operation A satisfies the conditions of `glued_isCandidate`. -/
theorem ringA_good : GoodGadget ringAdj attAIdx (fun i => NewA.u i) (fun _ : Fin 4 => 3) 5 where
  conn := by decide +kernel
  euler := by decide +kernel
  base_edge := by decide +kernel
  cross_edge := by decide +kernel
  new_edge := by decide +kernel
  base_link := by decide +kernel
  new_link := by decide +kernel
  base_degree := by decide +kernel
  new_degree := by decide +kernel

/-- **Lemma 27, structural part.**  If `X` is a 4-candidate with induced outer cycle, then
`opA X` is a 4-candidate.  (For the diamond, whose outer cycle has a chord, see
`G16_isCandidate`.) -/
theorem opA_isCandidate {X : MarkedGraph} (h : X.IsCandidate) (hind : X.OuterInduced) :
    (opA X).IsCandidate :=
  glued_isCandidate (G := X.G) (H := ringA) (att := attA X) _ _ _ (h.isBase hind)
    ringA_good (fun _ _ => Iff.rfl) (attA_iff X) (fun _ => rfl)

theorem opA_outerInduced (X : MarkedGraph) : (opA X).OuterInduced := by
  constructor
  · show ¬ ringAdj (.u 0) (.u 2) = true
    decide
  · show ¬ ringAdj (.u 1) (.u 3) = true
    decide

end Conjecture30
