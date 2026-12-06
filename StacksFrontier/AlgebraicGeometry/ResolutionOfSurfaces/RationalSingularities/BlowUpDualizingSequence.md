# The exceptional restriction sequence for a dualizing module

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.BlowUpDualizingSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For the blowup X of the maximal ideal of a Noetherian local ring, with exceptional immersion i : E → X, the module constructs the short exact sequence
`0 → ω_X(1) → ω_X → i_*i^*ω_X → 0`
for a dualizing module ω_X (`exists_shortExact_schemeTwist_dualizing`). The first map comes from the exceptional ideal inclusion ℐ_E ≅ 𝒪_X(1) → 𝒪_X tensored with ω_X, and the last can be chosen as the unit of `i^* ⊣ i_*` (`exists_shortExact_schemeTwist_dualizing_unit`). Injectivity on the left (`mono_whiskerLeft_exceptionalIdealMap`) is checked on stalks at the associated points of ω_X (Tag 0AVL): there every nonzerodivisor of the local ring is a unit, so the stalk of the inclusion ℐ_E → 𝒪_X, a map between free modules of rank one, is bijective (`bijective_stalkLinearMap_exceptionalIdealMap`, from `bijective_of_rankOne_of_isUnit_of_isSMulRegular`). Right exactness of tensor product identifies the cokernel, which is supported on the closed subscheme as a pushed-forward module; for the unit form, the unit of `i^* ⊣ i_*` kills the inclusion (`exceptionalIdealMap_comp_unit_eq_zero`).

`isZero_firstCohomology_dualizingTwist_of_restrictionVanishing` supplies the restriction sequence, quasi-coherence and eventual vanishing in the downward induction on twists. Its remaining cohomological input is that H¹ of each nonnegative twist of the restriction i^*ω_X vanishes on E. It does not need to identify the restriction as the twist of a particular dualizing module on E. The module docstring also announces a variant with the curve vanishing stated for such a module on E, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/BlowUpDualizingSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 15 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.BlowUpDualizing.isZero_firstCohomology_dualizingTwist_of_curveVanishing`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
