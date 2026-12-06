# The defining ideal of a zero scheme on affines

Module `StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.ZeroSchemeIdeal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module L on a scheme, `isFiniteLocallyFree_of_isInvertible` forgets the rank-one constraint in its finite locally free structure. This gives `isFinitePresentation_of_isInvertible` and, on any affine open U, `finitePresentation_sections_of_isInvertible` for `Γ(U, L)` over `Γ(U, 𝒪_X)`.

For a global section s, `zeroScheme_ideal` identifies the ideal of `Z(s)` on U with the span of `ϕ(s|_U)` for all linear functionals on `Γ(U, L)`. On a principal subopen, sections and functions localize; since `Γ(U, L)` is finitely presented, linear functionals after localization come from the original ones up to an inverted scalar. Their values therefore generate the extended ideal. The affine-local ideals are compatible, so the ideal-sheaf construction returns precisely those ideals. There is no regularity hypothesis on s.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02OQ](https://stacks.math.columbia.edu/tag/02OQ) | `zeroScheme_ideal` | the defining ideal |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/ZeroSchemePullback/ZeroSchemeIdeal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
