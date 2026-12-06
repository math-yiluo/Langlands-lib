# Small factorization through a countable derived coproduct

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.SmallFactorizationThroughSums`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_factorization_of_sum_of_derivedObjectSize_le`: for a threshold κ₀ depending only on `C` and `O`, if κ ≥ κ₀ and E has derived size at most κ, any map E → ⨁ₙ Kₙ factors as E → ⨁ₙ E′ₙ → ⨁ₙ Kₙ via a family E′ₙ → Kₙ with each E′ₙ of derived size at most κ. On complexes, sections of a sum are finite sums of their components (`exists_finset_sum_sigma_components`) and the coordinate projections `sigmaProj` commute with differentials. Taking the coordinate images (`componentImage`, built from `imageComplexSubmodule`) of a small complex gives a factorization through a sum of small subcomplexes (`exists_factorization_componentImage`). The derived statement uses small quasi-isomorphic subcomplexes and compatibility of localization with countable coproducts (`sigmaQIso`). The summands here are countably indexed, with no cartesianness required.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0GYZ](https://stacks.math.columbia.edu/tag/0GYZ) | `exists_factorization_of_sum_of_derivedObjectSize_le` | part (2) for D(O) in place of QC(O): cartesianness dropped from the source and from the summands |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/SmallFactorizationThroughSums.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
