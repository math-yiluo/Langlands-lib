# Closed embedding into a separated finitely presented scheme

Module `StacksFrontier.AlgebraicGeometry.Limits.SeparatedFinitePresentationEmbedding`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a separated morphism `f : X → S` of finite type (`LocallyOfFiniteType` and `QuasiCompact`) with `S` quasi-compact and quasi-separated, `exists_isClosedImmersion_into_isSeparated_finitePresentation` factors `f` as a closed immersion `i : X → X'` followed by a morphism `X' → S` that is separated and of finite presentation. No surjectivity of `f` is needed.

The proof starts from a factorisation `X → Y → S` through a closed immersion with `Y → S` of finite presentation, not necessarily separated (`exists_finitePresentation_closedImmersion`). The closed immersion `X → Y` is the limit of a directed system of closed immersions `Dⱼ → Y` of finite presentation (`exists_isLimit_closedImmersion_finitePresentation`); since the limit `X` is separated over `S`, `eventually_isSeparated_of_isLimit` makes some stage `Dⱼ` separated over `S`. That stage is `X'`, and the projection `X → Dⱼ` is a closed immersion because its composite with `Dⱼ → Y` is the closed immersion `X → Y`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01ZJ](https://stacks.math.columbia.edu/tag/01ZJ) | `exists_isClosedImmersion_into_isSeparated_finitePresentation` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/SeparatedFinitePresentationEmbedding.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
