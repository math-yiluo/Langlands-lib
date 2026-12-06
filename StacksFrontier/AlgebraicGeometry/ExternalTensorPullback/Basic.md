# Tensor products and scheme pullback

Module `StacksFrontier.AlgebraicGeometry.ExternalTensorPullback.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any morphism of schemes g : X ⟶ Y and any two modules A, B on Y, `schemePullbackTensorIso` identifies the pullback g^*(A ⊗ B) of their tensor product sheaf with the tensor product g^*A ⊗ g^*B of their pullbacks. It packages the imported comparison morphism `Stacks.RingedSpace.comparison` for the underlying morphism of ringed spaces, which is an isomorphism by the imported `Stacks.PullbackTensorIso.isIso_comparison`; no flatness assumption is needed. The second construction, `tensorSheafMapIso`, applies isomorphisms A ≅ A' and B ≅ B' in the two arguments to identify A ⊗ B with A' ⊗ B' on a fixed scheme.

The pullback of an external tensor product along a pair of morphisms and the immersion into projective space announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ExternalTensorPullback/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Tag01VSPullbackTensor.exists_isImmersion_over_twist_of_segreTwist`, `Stacks.Tag01VSPullbackTensor.pullbackCompCongrIso`, `Stacks.Tag01VSPullbackTensor.pullbackLift_externalTensorProductIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
