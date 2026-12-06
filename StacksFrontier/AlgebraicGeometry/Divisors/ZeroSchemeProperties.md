# Local equations of a section’s zero scheme

Module `StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeProperties`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let L be invertible on X, s global, and U affine with an `𝒪_X(U)`-linear trivialization of `L(U)` sending `s|_U` to a. `AlgebraicGeometry.zeroScheme_ideal_of_trivialization` gives the zero-scheme ideal `(a)` on U: every functional evaluates on `s|_U` to a multiple of a, and the trivialization itself evaluates to a.

Every point has a trivializing affine neighbourhood, so the zero scheme is locally principal (`AlgebraicGeometry.isLocallyPrincipal_zeroScheme`). No non-zero-divisor hypothesis is imposed; local principality alone does not give an effective Cartier divisor.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02OR](https://stacks.math.columbia.edu/tag/02OR) | `isLocallyPrincipal_zeroScheme` | locally_principal |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/ZeroSchemeProperties.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
