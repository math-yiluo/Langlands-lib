# Comparing the two quasi-coherence predicates on a small site

Module `StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentOnSiteOfPresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Presentation.hasGlobalPresentation` lifts a Mathlib presentation to the presentation universe. The lift preserves the requisite colimits (`preservesColimitsOfSize_uliftForPresentationFunctor'`); hence `QuasicoherentData.isQuasicoherentOnSite` and `isQuasicoherentOnSite_of_isQuasicoherent` give the local implication.

Conversely, `HasGlobalPresentation.nonempty_presentation_of_small_sections` descends a global presentation to a Mathlib presentation when the global sections of every sheaf of `R`-modules are `Type r`-small, `r` being the universe of the rings and of the module sections. It replaces the lifted free objects with free modules indexed by small generating families, then descends the cokernel property using the faithful lift and `uliftForPresentationMapDown` to lower each lifted morphism. `small_sections_of_univLE` supplies that smallness under `UnivLE.{max u v r, r}`, that is, when the object and morphism universes of the site fit in `r`. Applying this on a family of slices gives `IsQuasicoherentOnSite.nonempty_quasicoherentData`.

`isQuasicoherent_iff_isQuasicoherentOnSite` states the equivalence for module sections in the ring universe, with that universe bound and sheafification and the locally bijective characterization on all slices. This bound is not available for the usual big fppf site with sections in the lower universe. The module docstring also announces left exactness of the universe lift and the failure of the universe bound on a big site, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Topologies/QuasicoherentOnSiteOfPresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 14 are kept. The 6 left out are not needed by the results for which the extract is made: `SheafOfModules.faithful_uliftForPresentationFunctor`, `SheafOfModules.full_uliftForPresentationFunctor`, `SheafOfModules.preservesFiniteLimits_uliftForPresentationFunctor`, `SheafOfModules.preservesLimitsOfShape_sheafCompose_uliftFunctor`, `SheafOfModules.uliftForPresentationKernelIso`, `not_univLE_succ`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
