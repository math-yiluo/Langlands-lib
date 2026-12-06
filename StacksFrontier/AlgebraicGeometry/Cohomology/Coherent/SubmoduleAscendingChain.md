# An embedded submodule as a categorical subobject

Module `StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.SubmoduleAscendingChain`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of modules `F : X.Modules` on a scheme `X` and a submodule `N : F.Submodule` (a family of submodules of the modules of sections, stable under restriction), `AlgebraicGeometry.SheafOfModules.Submodule.toSubobject N` is the subobject `Subobject.mk N.ιModules` of `F`. Here `ιModules` is the inclusion of `N` into `F` with its source written as an object of `X.Modules`, where the `Mono` instance that `Subobject.mk` needs is available. Neither Noetherianity nor coherence is assumed.

The module docstring also announces that `toSubobject` is an injective order embedding, the inclusion morphisms between submodules, quasi-coherence of the subobjects, and the ascending chain condition on quasi-coherent submodules (Tag 01Y8); none of them is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/SubmoduleAscendingChain.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 1 are kept. The 9 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SheafOfModules.Submodule.homOfLEModules`, `AlgebraicGeometry.SheafOfModules.Submodule.homOfLEModules_ιModules`, `AlgebraicGeometry.SheafOfModules.Submodule.isQuasicoherent_toSubobject`, `AlgebraicGeometry.SheafOfModules.Submodule.le_of_hom_comp_ιModules`, `AlgebraicGeometry.SheafOfModules.Submodule.toSubobject_injective`, `AlgebraicGeometry.SheafOfModules.Submodule.toSubobject_le_toSubobject`, `AlgebraicGeometry.SheafOfModules.Submodule.toSubobject_le_toSubobject_iff`, `AlgebraicGeometry.SheafOfModules.Submodule.underlyingIsoToSubobject`, `AlgebraicGeometry.exists_eventually_constant_quasicoherentSubmodules`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
