# The monoidal structure of pullback, restated for the lift to complexes

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.PullbackTensorComplexCoherence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f : X ⟶ Y of ringed spaces (`RingedSpace.{u, u}`), the file declares one local instance, `liftMonoidal`: a `Functor.Monoidal` structure on the pullback functor f^* of sheaves of modules, written as `StacksDraft.KFlat.modulePullback f`, for the monoidal structures given by the sheaf tensor product. It is `Stacks.PullbackSheafTensor.monoidal f`, whose oplax tensorator is the comparison f^*(A ⊗ B) ⟶ f^*A ⊗ f^*B of Tag 01CD and whose oplax unit is f^*𝒪_Y ≅ 𝒪_X, with its type ascribed at the spelling of the functor and of the sheaf of rings that the lift of f^* to cochain complexes uses. The two spellings agree only up to a conversion check, so the original structure is not found by instance search at that spelling. Being declared as a local instance, `liftMonoidal` is an instance elsewhere only where `attribute [local instance]` makes it one.

The module docstring announces the unit and associativity coherences of the comparison of total tensor complexes and its identification with a tensorator; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorComplexCoherence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.DerivedPullbackTensor.abelianModulesSheafTensor`, `Stacks.Cohomology.DerivedPullbackTensor.epsilon_pullbackComplex_zero`, `Stacks.Cohomology.DerivedPullbackTensor.isComparisonTensorator_sheafTensor`, `Stacks.Cohomology.DerivedPullbackTensor.isComparisonUnit_sheafTensor`, `Stacks.Cohomology.DerivedPullbackTensor.pullbackTensorComplexIso_eq_tensorator`, `Stacks.Cohomology.DerivedPullbackTensor.pullbackTensorComplexIso_leftUnitor`, `Stacks.Cohomology.DerivedPullbackTensor.pullbackTensorComplexIso_rightUnitor`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
