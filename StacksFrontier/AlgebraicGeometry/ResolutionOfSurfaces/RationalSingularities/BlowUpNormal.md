# Normality of the maximal-ideal blowup of a rational surface singularity

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.BlowUpNormal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a two-dimensional local normal Nagata domain `A` defining a rational singularity, every power of the maximal ideal 𝔪 is an integrally closed ideal (`isIntegrallyClosed_maximalIdeal_pow_of_definesRationalSingularity`). The proof works in a `RationalSingularitySituation` whose ideal sheaf 𝓘 = 𝔪𝒪_X is locally principal. An element of `A` integral over 𝔪ⁿ is then a global section of 𝓘ⁿ (`RationalSingularitySituation.mem_idealSheafGlobalSections_exceptionalIdealPow_of_isIntegralOver`): membership is checked on an affine cover (`mem_idealSheafGlobalSections_of_forall_restrict_mem_ideal`), where 𝓘 is principal on a normal domain and powers of a principal ideal are integrally closed. As 𝓘 is nonzero (`exceptionalIdeal_ne_bot`), hence effective Cartier, its global sections bring the element back into 𝔪ⁿ (`RationalSingularitySituation.isIntegrallyClosed_maximalIdeal_pow`). The situation used is the normalized blowup, which factors through the blowup of 𝔪, so 𝓘 is locally principal there (`isLocallyPrincipal_exceptionalIdeal_of_factorsThroughBlowUp`).

From these integrally closed powers, `isNormal_blowUp_maximalIdeal_rationalSingularitySituation` proves that the blowup of `Spec(A)` in 𝔪 is normal, Tag 0B4Z.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B4Z](https://stacks.math.columbia.edu/tag/0B4Z) | `isNormal_blowUp_maximalIdeal_rationalSingularitySituation` | In Situation 0B4W the blowup of Spec(A) in the maximal ideal is normal |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/BlowUpNormal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
