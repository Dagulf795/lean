# Conjecture 30 of Dvořák, Lidický and Mohar is false

This repository contains

* the paper **“An infinite family of counterexamples to a conjecture of Dvořák, Lidický and Mohar
  on bichromatic-forbidding 4-candidates”** —
  [`paper/conjecture30_refutation.pdf`](paper/conjecture30_refutation.pdf)
  (LaTeX source in [`paper/conjecture30_refutation.tex`](paper/conjecture30_refutation.tex));
* a **Lean 4 / Mathlib formalisation** of its core results, in [`Conjecture30/`](Conjecture30);
* the scripts that verify the computational claims of the paper and generate the data files of the
  formalisation, in [`scripts/`](scripts).

![The question, the three operations, the 19-vertex counterexample and the infinite family](media/conjecture30.png)

Conjecture 30 of Z. Dvořák, B. Lidický and B. Mohar, *On a conjecture concerning 4-coloring of
graphs with one crossing* ([arXiv:2504.08327](https://arxiv.org/abs/2504.08327)) states that every
bichromatic-forbidding 4-candidate can be obtained from the diamond by a sequence of the operations
described in their Lemmas 27, 28 and 29 (Operations A, B, C below).  The paper shows that this
fails for a 19-vertex graph `M`, for 38 further graphs on 20 and 21 vertices, and for an infinite
family on `19 + 4k` vertices.

All 39 counterexamples on at most 21 vertices have the same anatomy: one fixed annulus glued onto
a *core* (a 5-candidate with induced outer cycle `v₁…v₅`, `deg v₃ ≥ 4` and no "paired"
4-colouring).  This is a recipe, not only a description: gluing the annulus onto any core gives a
counterexample, and at every order the bichromatic-forbidding 4-candidates whose outer vertices
have degrees `4, 4, 4, 5` are exactly the graphs obtained in this way (Theorem 3 of the paper).

## The formal statement

```lean
/-- Conjecture 30 of Dvořák, Lidický and Mohar. -/
def Conjecture30Statement : Prop :=
  ∀ C : MarkedGraph, C.IsCandidate → C.BichromaticForbidding → Generated C

theorem conjecture30_false : ¬ Conjecture30Statement

theorem infinitely_many_counterexamples (k : ℕ) :
    ∃ C : MarkedGraph, Fintype.card C.V = 19 + 4 * k ∧ C.IsCandidate ∧
      C.BichromaticForbidding ∧ ¬ Generated C
```

Both are in [`Conjecture30/Family.lean`](Conjecture30/Family.lean).  The definitions they rest on:

* **`MarkedGraph`** (`Basic.lean`): a finite simple graph with a marked 4-cycle (the outer cycle).
  Marked graphs are compared up to graph isomorphisms carrying the marked cycle to the marked
  cycle, up to a rotation or reflection.
* **`BichromaticForbidding`** (`Basic.lean`): no proper 4-colouring `c` has
  `c v₁ = c v₃` and `c v₂ = c v₄` on the marked cycle `v₁v₂v₃v₄`.
* **`IsCandidate`** (`Basic.lean`): a combinatorial description of 4-candidates that does not
  mention embeddings — the graph is connected with `|E| = 3|V| − 7`; every edge of the marked
  cycle lies in exactly one triangle and every other edge in exactly two; the neighbourhood of
  every vertex induces a connected graph; and every vertex off the marked cycle has degree at
  least five.  A graph with a 4-cycle `Q` has these properties if and only if it has a plane
  embedding as a 4-candidate with outer face `Q` (Section 8 of the paper gives the short
  argument, which uses the classification of surfaces and is *not* formalised).
* **`opA`, `opB`, `opC`, `Generated`** (`Operations.lean`): the constructions of Lemmas 27, 28, 29,
  defined for *arbitrary* marked graphs, and the class of marked graphs obtained from the diamond
  by them.  No planarity, candidate, inducedness or degree hypothesis is imposed, so `Generated`
  contains everything obtainable from the diamond under any reading of the conjecture, and
  `¬ Generated C` means that `C` is not obtainable under any reading.
* **`InFamily`** (`Generating.lean`): the family `𝒢` exactly as the paper defines it — every graph
  of a generating sequence is a 4-candidate, and Operations B and C are applied only when the
  outer cycle is induced.  It is contained in `Generated`, so the conjecture is also refuted in
  this formulation (`conjecture30Family_false`).

## What is formalised

| Paper | Lean | File |
|---|---|---|
| Signature obstruction (Lemma 5, Lemma 17): outer degrees `5,4,4,4` are never generated | `not_generated_of_signature` | `Obstruction.lean` |
| Order obstruction (Lemma 6): orders are `4` or `4+12a+4b+3c`, `a ≥ 1`, `c ≤ a`; never `17, 18, 21, 22, 25, 26` | `StrictGenerated.card_eq`, `StrictGenerated.card_ne` | `Orders.lean` |
| Lemma 6(iii), both directions: the orders of the members of `𝒢` are exactly `4` and `4+12a+4b+3c`, `a ≥ 1`, `c ≤ a` | `inFamily_card_iff`, `inFamily_card_realised` | `Generating.lean` |
| Operation A preserves 4-candidates with induced outer cycle, and Operation C applies to its output and gives a 4-candidate (structural parts of DLM Lemmas 27, 29) | `opA_isCandidate`, `opC_opA_isCandidate` | `Gluing.lean`, `Generating.lean` |
| `M` is a 4-candidate (Prop. 7) | `M_isCandidate` | `Seed.lean` |
| `M` is bichromatic-forbidding (Prop. 8), two proofs | `M_bichromaticForbidding`, `M_bichromaticForbidding'` | `Seed.lean`, `Orders.lean` |
| `M` is not generated (Cor. 10) | `M_not_generated` | `Seed.lean` |
| Annulus transfer (Lemma 11) | `opD_bichromaticForbidding_iff` | `Annulus.lean` |
| Annulus gluings are never generated | `opD_not_generated` | `Annulus.lean` |
| Gluing (Lemma 14), in both directions: the annulus glued onto `F` is a 4-candidate if and only if `F` is a 5-candidate with induced outer cycle and `deg v₃ ≥ 4` | `opD_isCandidate`, `opD_gluing`, `isCandidate_of_opD_isCandidate`, `opD_isCandidate_iff` | `Gluing.lean`, `Fingerprint.lean` |
| Theorem 3(i): every core gives a counterexample — the annulus glued onto a core is a bichromatic-forbidding 4-candidate that is not generated | `opD_of_core` | `Gluing.lean` |
| Theorem 3(ii), the fingerprint of the annulus, at every order and with no enumeration: a marked graph is a 4-candidate with outer degrees `5, 4, 4, 4` if and only if it is the annulus glued onto a 5-candidate with induced outer cycle and `deg v₃ ≥ 4`; it is moreover bichromatic-forbidding if and only if it is the annulus glued onto a core | `MarkedGraph.IsDisk.exists_opD_iso`, `candidate_signature_iff`, `signature_iff_core` | `Fingerprint.lean` |
| Not every counterexample is an annulus gluing: the members on `23, 27, …` vertices of the infinite family are not | `G_succ_not_iso_opD` | `Fingerprint.lean` |
| The general gluing theorem behind Lemma 14 and the statements on Operations A and C: a finite gadget glued onto a triangulated disc gives a 4-candidate if nine decidable conditions on the gadget hold | `glued_isCandidate` | `Gadget.lean` |
| The core `K` is a 5-candidate with no paired colouring (Prop. 12) | `Census.k_19_5711_spec`, `K_pairedForbidding` | `Cores.lean`, `Annulus.lean` |
| `M` is the annulus glued onto `K` (Prop. 13) | `opD_K_iso_M` | `Annulus.lean` |
| Operation B preserves 4-candidates and being bichromatic-forbidding (DLM Lemma 28) | `opB_isCandidate`, `opB_bichromaticForbidding` | `Candidate.lean`, `Coloring.lean` |
| Peeling (Prop. 16): `X` not generated ⟹ `B(X)` not generated | `opB_not_generated` | `Peeling.lean` |
| Theorem 2 (infinite family) | `infinitely_many_counterexamples` | `Family.lean` |
| Theorem 1: each of the 39 graphs is a bichromatic-forbidding 4-candidate that is not generated | `Census.counterexamples_spec` | `Census.lean` |
| Theorem 3(iii): each of the 39 graphs is the annulus glued onto a 5-candidate (its graph minus the outer cycle) that has an induced outer cycle and no paired colouring — a core; no generated graph is an annulus gluing | `Census.structure_theorem`, `Census.structure_theorem_core`, `generated_not_iso_opD` | `Cores.lean`, `CoreTheorem.lean`, `Structure.lean` |
| Theorem 1: the diamond, `A(diamond)`, the two `C(A(diamond))` and `B(A(diamond))` are generated bichromatic-forbidding 4-candidates; the two `C(A(diamond))` are not isomorphic | `examples_generated`, `G16_isCandidate`, …, `G19a_not_iso_G19b` | `Examples.lean` |

All finite checks are evaluated by the Lean kernel (`decide +kernel`); there is no `sorry` and no
`native_decide`, and the only axioms used are `propext`, `Classical.choice` and `Quot.sound`
(check with `lake env lean scripts/Audit.lean`).

## What is not formalised

* The **completeness of the enumeration** of Dvořák, Lidický and Mohar.  That there are no
  bichromatic-forbidding 4-candidates on at most 21 vertices other than the 44 treated here — and
  hence that `M` is the *smallest* counterexample — is taken from their published data.
  `scripts/verify_conjecture30.py` checks every graph in their lists (it is a valid 4-candidate;
  whether it is bichromatic-forbidding; the counts agree with their Table 1), but neither the
  script nor Lean re-derives that the lists are complete.  Theorem 4 of the paper additionally
  relies on the counts in Table 1 of their paper for 22 to 28 vertices.
* The equivalence between `IsCandidate` and the topological definition of a 4-candidate.
* Proposition 18 (all readings of the conjecture generate the same 4-candidates; not needed for
  the formal statements, by the choice of `Generated`).
* The colouring parts of Lemmas 27 and 29 of Dvořák, Lidický and Mohar: that Operations A and C
  preserve the bichromatic-forbidding property.  (For Operation B this is formalised, and the
  five members of `𝒢` on at most 21 vertices are checked individually.)  The refutation does not
  use them.

## Building

Install [elan](https://github.com/leanprover/elan), then

```sh
lake exe cache get   # download a pre-built Mathlib
lake build           # checks everything; a minute or two
lake env lean scripts/Audit.lean   # print the axioms used by the main results
```

The project uses Lean `v4.36.0` and the matching Mathlib release (see `lean-toolchain`,
`lakefile.toml`, `lake-manifest.json`).

## Files

| File | Contents |
|---|---|
| `Conjecture30/Basic.lean` | marked graphs, isomorphism, `BichromaticForbidding`, `IsCandidate` |
| `Conjecture30/Operations.lean` | the diamond, Operations A, B, C, `Generated` |
| `Conjecture30/Obstruction.lean` | the degree-signature obstruction |
| `Conjecture30/Peeling.lean` | Operation B can be undone; the peeling argument |
| `Conjecture30/Coloring.lean` | a verified backtracking search for colouring extensions; Operation B and colourings |
| `Conjecture30/Certificate.lean` | checking that a concrete graph is a 4-candidate |
| `Conjecture30/Candidate.lean` | Operation B preserves 4-candidates |
| `Conjecture30/Seed.lean` | the minimal counterexample `M` |
| `Conjecture30/Family.lean` | the infinite family and the main theorems |
| `Conjecture30/Census.lean` | the 39 counterexamples on at most 21 vertices (generated file) |
| `Conjecture30/Annulus.lean` | the annulus transfer, the core `K`, `M` as an annulus gluing |
| `Conjecture30/Orders.lean` | the order obstruction |
| `Conjecture30/Examples.lean` | the five generated graphs on at most 21 vertices (generated file) |
| `Conjecture30/Structure.lean` | 5-candidates; identifying annulus gluings of concrete graphs |
| `Conjecture30/Cores.lean` | the pentagonal cores of the 39 counterexamples (generated file) |
| `Conjecture30/Gadget.lean` | the general gluing theorem: a gadget glued onto a triangulated disc is a 4-candidate |
| `Conjecture30/Gluing.lean` | Lemma 14 (annulus gluings are 4-candidates), cores, Operation A preserves 4-candidates |
| `Conjecture30/Generating.lean` | 4-candidates up to isomorphism, Operation C after A, the family `𝒢`, Lemma 6(iii) |
| `Conjecture30/CoreTheorem.lean` | Theorem 3(iii) in terms of cores |
| `Conjecture30/Fingerprint.lean` | the converse of Lemma 14; 4-candidates with outer degrees `5, 4, 4, 4` are exactly the annulus gluings |
| `scripts/verify_conjecture30.py` | verifies the computational claims of the paper (74 checks) |
| `scripts/gen_lean_data.py` | generates `Census.lean` and `Cores.lean` from the enumeration data |
| `scripts/make_figure.py` | draws `media/conjecture30.svg` |
| `scripts/gen_examples.py` | generates `Examples.lean` |
| `scripts/Audit.lean` | prints the axioms used by the main results |

## Scripts and data

The scripts use only the Python 3 standard library.  The enumeration data of Dvořák, Lidický and
Mohar is not redistributed here; download `graphs_by_order_21.pkl` from
<https://lidicky.name/pub/mindeg5/>.  The scripts read it with a restricted unpickler, so that
loading the file cannot execute code.

```sh
python3 -I scripts/verify_conjecture30.py /path/to/graphs_by_order_21.pkl
python3 -I scripts/gen_lean_data.py /path/to/graphs_by_order_21.pkl census > Conjecture30/Census.lean
python3 -I scripts/gen_lean_data.py /path/to/graphs_by_order_21.pkl cores > Conjecture30/Cores.lean
python3 -I scripts/gen_examples.py > Conjecture30/Examples.lean
```

Nothing produced by the scripts is trusted by Lean: the generated files contain only adjacency
lists and certificates (a walk through all vertices, an ordering of each neighbourhood, a vertex
order for the colouring search), and every property is re-proved from them.

The paper is built with `tectonic paper/conjecture30_refutation.tex` (or `pdflatex`).
