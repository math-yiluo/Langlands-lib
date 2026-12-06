# An effective Cartier divisor lowers local topological dimension

Module `StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.DimensionDrop`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `D` be an effective Cartier divisor on `X` and `x` a point of `D`. If the local topological Krull dimension `stacksTopologicalKrullDimAt` of `X` at the image of `x` is finite, `topologicalKrullDimAt_subscheme_lt` gives a strict inequality: the local topological dimension of `D` at `x` is smaller.

Choose an affine chart where the divisor is cut out by a nonzerodivisor, and shrink to a basic open through the image of `x` whose dimension attains the ambient local dimension. The corresponding chart of the divisor has coordinate ring the localization of the quotient by the nonzerodivisor. Its dimension plus one is bounded by the dimension of the localized ambient ring. The local dimension of the divisor is at most the dimension of that chart, so the finite ambient dimension yields the strict inequality. No local Noetherianity is required in this statement.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [056N](https://stacks.math.columbia.edu/tag/056N) | `topologicalKrullDimAt_subscheme_lt` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartier/DimensionDrop.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
