# Affine complement of a locally principal closed subscheme

Module `StacksFrontier.AlgebraicGeometry.Divisors.LocallyPrincipalComplementAffine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isAffineHom_compl_of_isLocallyPrincipal` states that the inclusion of the open complement of the support of a locally principal ideal sheaf into the ambient scheme is affine. It is the imported `isAffineHom_ι_compl_support_of_isLocallyPrincipal`, whose proof finds the complement locally as a principal open D(a). `isAffineHom_compl_of_isEffectiveCartierDivisor` applies it to an effective Cartier divisor, which is locally principal; regularity of the local equation is not used. Neither requires the ambient scheme to be affine; the conclusion concerns an affine morphism, not an affine source scheme.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07ZT](https://stacks.math.columbia.edu/tag/07ZT) | `isAffineHom_compl_of_isLocallyPrincipal` |  |
| [07ZU](https://stacks.math.columbia.edu/tag/07ZU) | `isAffineHom_compl_of_isEffectiveCartierDivisor` | affineness |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/LocallyPrincipalComplementAffine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
