# Supported sections and flat pullback

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.SupportedSectionsFlatPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let U ⊆ X be open, with inclusion i, and let F be an 𝒪_X-module. `exists_supportedSectionsPullbackKernelIso` identifies the subsheaf of sections supported in X ∖ U with ker(F → i_* i^* F), compatibly with the inclusions into F.

For a flat j : Y → X, assume i is affine and F quasi-coherent. Then `exists_pullbackSupportedSectionsIso_of_flat` identifies the pullback of the supported subsheaf with the subsheaf of j^* F supported in j⁻¹(X ∖ U), compatibly with inclusion. `flatPullbackSupportedSectionsCokernelIso` gives the corresponding isomorphism of quotients. Affine base change makes the adjunction unit invertible on the pulled-back target of the original unit; the restricted original unit is also invertible. These facts identify the two kernels by their vanishing conditions, and flat pullback preserves kernels. Pullback preserves cokernels as a left adjoint. Independently, `submoduleIso` restricts a sheaf isomorphism matching submodules on every open, and `supportedSectionsCokernelIso` applies this to quotients by a fixed support condition.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/SupportedSectionsFlatPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
