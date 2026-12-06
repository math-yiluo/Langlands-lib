# Tensor–internal Hom adjunction for presheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.TensorHomAdjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a presheaf of commutative rings on a category `C`. For presheaves of `O`-modules `F,G,H`, `Stacks.PresheafOfModules.InternalHom.presheafTensorHomEquivAux` gives the bijection `Hom(F ⊗ G,H) ≃ Hom(F,internalHom O G H)`. The ring and module values are in universe `max u v w`, where `u,v` are the object and morphism universes of `C`.

The map `curryGlobal` sends a morphism `b : F ⊗ G ⟶ H` and a section `x ∈ F(U)` to the morphism on `C/U` that sends `y ∈ G(T)` to `b_T(x|_T ⊗ y)` over each arrow `T ⟶ U`. The inverse `uncurryGlobal` evaluates a slice morphism at the identity object, then extends the resulting bilinear map by the tensor universal property. These operations respect restriction and are inverse by evaluation on pure tensors and naturality of the slice morphisms.

`presheafTensorHomAdjunction` packages the bijection, natural in `F` and `H`, as the adjunction of right tensoring by `G` and internal Hom out of `G`. It is stated for presheaves and assumes no sheaf condition.

The module docstring lists `Stacks.PresheafOfModules.InternalHom.presheafTensorHomEquiv` and `presheafTensorHomEquiv_apply` as main results; they are not in this file, where the bijection is `presheafTensorHomEquivAux`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03EO](https://stacks.math.columbia.edu/tag/03EO) | `presheafTensorHomAdjunction` | presheaf_tensor_hom_adjunction |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Presheaf/TensorHomAdjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 26 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.PresheafOfModules.InternalHom.presheafTensorHomEquiv`, `Stacks.PresheafOfModules.InternalHom.presheafTensorHomEquiv_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
