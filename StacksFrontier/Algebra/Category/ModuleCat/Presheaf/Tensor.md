# Tensor product of presheaves of modules in independent universes

Module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.Tensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a presheaf of commutative rings on a category `C`. For two presheaves of `O`-modules `F,G` with section universes `z,z₁`, `PresheafOfModules.tensorObj F G` has value `F(X) ⊗[O(X)] G(X)` and section universe `max z z₁`. Restrictions send a pure tensor to the tensor of the restrictions of its factors. The module-level construction `ModuleCat.tensorRestrictMap` gives the corresponding linear map to the restriction of scalars of the target tensor product for a ring map and two semilinear maps over it; its two rings have a common universe.

`PresheafOfModules.tensorMk` makes a morphism out of the tensor product from a family of bilinear maps on sections commuting with restriction, by applying the tensor universal property at every object. `PresheafOfModules.tensorObj_hom_ext` shows that agreement on pure tensors suffices for equality. In particular `PresheafOfModules.tensorHom` acts on a pair of morphisms by tensoring them objectwise; the identity, composition and additivity laws follow by evaluation on pure tensors.

The curried bifunctor `PresheafOfModules.tensorBifunctor` is additive in both variables (`tensorBifunctor_additive`, `tensorBifunctor_obj_additive`). No coherence isomorphisms or comparison with a monoidal structure are constructed here. The construction permits both section universes to vary independently of the ring universe.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Presheaf/Tensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 29 are kept. The 6 left out are not needed by the results for which the extract is made: `ModuleCat.smul_tmul_restrictScalars`, `ModuleCat.tmul_smul_restrictScalars`, `PresheafOfModules.app_zero_apply`, `PresheafOfModules.naturality_of_restrictₛₗ`, `PresheafOfModules.tensorHom_zero_left`, `PresheafOfModules.tensorHom_zero_right`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
