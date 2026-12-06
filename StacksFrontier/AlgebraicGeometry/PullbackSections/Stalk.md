# Functions on the spectrum of a stalk

Module `StacksFrontier.AlgebraicGeometry.PullbackSections.Stalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `y ∈ Y`, the canonical `Spec 𝒪_(Y, y) → Y` maps into every open neighbourhood `U ∋ y` (`AlgebraicGeometry.le_preimage_fromSpecStalk_of_mem`), since its image consists of points specializing to y. On sections over U, the map to global functions on the spectrum is the germ at y followed by the identification of the stalk ring with those global functions (`fromSpecStalk_appLE_top` and `fromSpecStalk_appLE_top_apply`).

When U is affine this realizes the global-functions ring as the localization of `𝒪_Y(U)` at the complement of the prime of y (`isLocalization_sections_fromSpecStalk`). The proof transports the localization description of the stalk across the global-functions isomorphism.

The module docstring and its title announce the identification of the sections of a quasi-coherent pullback to `Spec 𝒪_(Y, y)` with the stalk; that comparison is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PullbackSections/Stalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 4 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.isLocalizedModule_pullbackSectionₗ`, `AlgebraicGeometry.Scheme.Modules.pullbackSectionsModule`, `AlgebraicGeometry.Scheme.Modules.pullbackSectionₗ`, `AlgebraicGeometry.Scheme.Modules.pullbackSectionₗ_apply`, `AlgebraicGeometry.exists_fromSpecStalkSectionsStalkLinearEquiv`, `AlgebraicGeometry.fromSpecStalkPullbackModule`, `AlgebraicGeometry.fromSpecStalkSectionsStalkEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
