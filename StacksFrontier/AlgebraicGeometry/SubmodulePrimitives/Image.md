# Submodule sheaves of sections locally in an image

Module `StacksFrontier.AlgebraicGeometry.SubmodulePrimitives.Image`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : A ⟶ F` of `𝒪_X`-modules on a scheme `X`, `ofHom` defines the submodule sheaf whose sections locally lift along f. `mem_ofHom_iff` states this pointwise on neighbourhoods, and `le_obj_ofHom` includes the sectionwise range. `imageModule` and `imageModuleι` give the associated module and inclusion; `toImageModule` factors f through them.

When `f` is a monomorphism the factor map is a monomorphism (`mono_toImageModule`) and locally surjective, hence an isomorphism (`isIso_toImageModule`, `imageIso`). Its surjectivity on sections proves `obj_ofHom_of_mono`: local and sectionwise images then agree over every open. `ofSubobject` and `ofSubobjectIso` apply the construction to the representing monomorphism of a categorical subobject.

The module docstring also announces that `imageIso` carries the inclusion to f and that every monomorphism or subobject into F is isomorphic over F to the inclusion of a concrete submodule; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SubmodulePrimitives/Image.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 14 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.SubmodulePrimitives.exists_submodule_of_mono`, `Stacks.AlgebraicGeometry.SubmodulePrimitives.exists_submodule_of_subobject`, `Stacks.AlgebraicGeometry.SubmodulePrimitives.imageIso_hom_imageModuleι`, `Stacks.AlgebraicGeometry.SubmodulePrimitives.imageIso_hom_imageModuleι_assoc`, `Stacks.AlgebraicGeometry.SubmodulePrimitives.imageIso_inv_comp`, `Stacks.AlgebraicGeometry.SubmodulePrimitives.imageIso_inv_comp_assoc`, `Stacks.AlgebraicGeometry.SubmodulePrimitives.imageModuleι_app_toImageModule_app`, `Stacks.AlgebraicGeometry.SubmodulePrimitives.imageModuleι_eq_ι`, `Stacks.AlgebraicGeometry.SubmodulePrimitives.mono_imageModuleι`, `Stacks.AlgebraicGeometry.SubmodulePrimitives.subobjectMk_imageModuleι`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
