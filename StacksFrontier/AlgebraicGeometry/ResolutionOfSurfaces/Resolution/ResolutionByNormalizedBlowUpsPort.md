# Reducing the normalized blowup problem to complete local rings

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.ResolutionByNormalizedBlowUpsPort`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An alteration from a regular scheme over a Noetherian normal local domain forces its maximal-ideal completion to be normal (`AlgebraicGeometry.isNormalRing_adicCompletion_of_regular_alteration`, by Tags 0BGI and 0BGH). In particular this applies to an ordinary resolution (`AlgebraicGeometry.isNormalRing_adicCompletion_of_isResolution`). Also, if the completion of a Noetherian local domain is a domain, an ordinary resolution pulls back to an ordinary resolution over the completion (`AlgebraicGeometry.isResolution_pullback_specMapAdicCompletion`). Regularity of the pullback follows from the proper completion comparison; integrality uses the dense open on which the original resolution is an isomorphism and flatness of the completion map.

For a Noetherian normal local domain A with an ordinary resolution, a resolution by normalized blowups of the spectrum of the completion descends to Spec A (`AlgebraicGeometry.hasResolutionByNormalizedBlowUps_of_isResolution_of_adicCompletion`), the completion being normal by the above and Nagata as a complete local ring. `AlgebraicGeometry.hasResolutionByNormalizedBlowUps_of_isResolution_of_complete` is the reduction for dimension two: if every complete two-dimensional Noetherian normal local domain with a resolution of singularities has a resolution by normalized blowups, so does every two-dimensional Noetherian normal local domain with one. It assumes the complete case and does not prove it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/ResolutionByNormalizedBlowUpsPort.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
