# Restricting a submodule sheaf along an open immersion

Module `StacksFrontier.AlgebraicGeometry.SubmoduleRestrict.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open immersion `f : Y ⟶ X` and a submodule sheaf `N` of an `𝒪_X`-module `F`, `restrictToObj` takes on `V ⊆ Y` the sections of N over `f(V)`, viewed as a submodule of the sections of `F|_Y`. Scalar closure uses the ring isomorphism on the image open. These submodules are compatible with restriction (`preRestrictTo`), and locality follows from locality for N by taking images of a covering of V, yielding `restrictTo`.

`mem_restrictTo_iff` and `mem_restrictTo` give the section membership criterion with or without the section comparison written explicitly. `restrictTo_toSheafOfModules` identifies the associated module sheaf with the restriction of the module sheaf of N; both take the same sections with the scalar action transported by the image-open isomorphism, and the identification is an equality holding by definition.

The module docstring also announces this comparison as an isomorphism compatible with the two inclusions; that form is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SubmoduleRestrict/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 6 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.SubmoduleRestrict.coe_restrictTo_obj`, `Stacks.AlgebraicGeometry.SubmoduleRestrict.restrictToIso`, `Stacks.AlgebraicGeometry.SubmoduleRestrict.restrictToIso_hom_ι`, `Stacks.AlgebraicGeometry.SubmoduleRestrict.restrictToIso_hom_ι_assoc`, `Stacks.AlgebraicGeometry.SubmoduleRestrict.restrictToIso_inv_ι`, `Stacks.AlgebraicGeometry.SubmoduleRestrict.restrictToIso_inv_ι_assoc`, `Stacks.AlgebraicGeometry.SubmoduleRestrict.restrictTo_toSheafOfModules'`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
