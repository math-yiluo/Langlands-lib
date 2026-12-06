# The standing proper curve situation

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.Situation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`CohenMacaulayCurveSituation` consists of a field k, a scheme X proper over Spec k, topological Krull dimension exactly one, and invertibility of the canonical ring map k → Γ(X, 𝒪_X). These are the fields of the structure. Despite the name, it does not include Cohen–Macaulayness, smoothness, or integrality of X as a separate hypothesis.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B5D](https://stacks.math.columbia.edu/tag/0B5D) | `CohenMacaulayCurveSituation` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/Situation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
