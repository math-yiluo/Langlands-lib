# Tensor additivity and total complexes on the site of opens

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafTensorAdditiveOnOpens`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of commutative rings on the site of opens of a space Y, with the space, rings, and modules in the same universe. The scoped instance `Stacks.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive` gives additivity of the sheaf tensor product in the first variable, and `sheafTensorObjAdditive` gives additivity after fixing the first factor. The scoped instance `hasMapBifunctorSheafTensor` supplies the total cochain complex of the tensor double complex of any two integer-indexed cochain complexes of R-modules.

These statements specialize the site-level instances `Stacks.SheafOfModules.Tensor.sheafTensor_additive`, `sheafTensor_obj_additive` and `hasMapBifunctor_sheafTensor`: essential smallness of the site gives sheafification of abelian groups and identifies the maps inverted by sheafification with locally bijective maps.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafTensorAdditiveOnOpens.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
