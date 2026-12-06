# The evaluation of an adjunction between right tensor functors

Module `StacksFrontier.CategoryTheory.Monoidal.RigidAdjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an adjunction `adj : tensorRight X ⊣ tensorRight Y` in a monoidal category, `Adjunction.tensorEvaluation` gives the candidate evaluation `Y ⊗ X ⟶ 𝟙_ C` as the preimage of the inverse left unitor `(λ_ Y).inv` under the adjunction bijection. `Adjunction.counit_app_unit_eq` identifies the counit at `𝟙_ C` with `(λ_ Y).hom ▷ X ≫ adj.tensorEvaluation`. Hence `Adjunction.isIso_tensorEvaluation`: the candidate evaluation is invertible if `tensorRight X` is an equivalence, since the counit is then invertible.

For the adjunction `tensorRightAdjunction X Y` of an exact pairing `ExactPairing X Y`, `tensorRightAdjunction_homEquiv` identifies its bijection with Mathlib's `tensorRightHomEquiv`, and `tensorRightAdjunction_tensorEvaluation` identifies the candidate with the pairing's evaluation `ε_ X Y` by a coherence computation. `ExactPairing.isIso_evaluation` concludes invertibility under the same equivalence hypothesis. The arbitrary adjunction does not have to satisfy a tensor-compatibility axiom for its candidate evaluation to be invertible.

The module docstring also announces a tensor-compatibility condition on such adjunctions, the equivalence of tensor-compatible adjunctions with exact pairings, a candidate coevaluation and the uniqueness of left duals up to unique isomorphism; none of these is in the file. The table's entry for Tag 0FFR is Mathlib's `rightDualIso`, recorded in a comment of the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FFR](https://stacks.math.columbia.edu/tag/0FFR) | `CategoryTheory.rightDualIso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Monoidal/RigidAdjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 7 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
