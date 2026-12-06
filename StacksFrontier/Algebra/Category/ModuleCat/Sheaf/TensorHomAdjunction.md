# Tensor–internal Hom adjunction for sheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorHomAdjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let (C,J) be a site with object universe u and morphism universe v, and R a sheaf of commutative rings. Use coefficient and module universe max(u,v); assume weak sheafification for additive groups, with its weak equivalences characterized by local bijectivity.

In `Stacks.SheafOfModules.InternalHom`, `sheafifyForgetAdjunction` exhibits module sheafification as left adjoint to forgetting the sheaf condition: restriction of scalars along the identity does not change the right adjoint. For a fixed module sheaf F, `sheafTensorHomAdjunction` constructs `Hom(F ⊗_R G, H) ≅ Hom(G, ℋom_R(F, H))`, natural in G and H, as an adjunction `F ⊗_R - ⊣ ℋom_R(F, -)` ([03EO](https://stacks.math.columbia.edu/tag/03EO), the induced hom-set adjunction for sheaves). It composes the presheaf tensor–Hom and sheafification adjunctions, then restricts along the fully faithful forgetful functor because the internal Hom already takes values in sheaves.

`tensorLeftAdjunction` transports the left adjoint to the localized monoidal structure. Uniqueness of right adjoints yields `ihomIsoInternalHomSecondFunctor` and its component `ihomIsoInternalHom`: the closed-structure internal Hom is the sheaf whose sections over U are the morphisms `F|_U ⟶ G|_U` on the slice site ([03EM](https://stacks.math.columbia.edu/tag/03EM)). The adjunction has F as the left tensor factor. The module docstring also lists the form with the tensor factor on the right, the resulting hom-set correspondence and its currying formula on sections; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorHomAdjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 5 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.InternalHom.reseatedTensorLeftAdjunction`, `Stacks.SheafOfModules.InternalHom.sheafTensorHomEquiv`, `Stacks.SheafOfModules.InternalHom.sheafTensorHomEquiv_apply`, `Stacks.SheafOfModules.InternalHom.sheafTensorRightHomAdjunction`, `Stacks.SheafOfModules.InternalHom.sheafifyForgetAdjunction_homEquiv`, `Stacks.SheafOfModules.InternalHom.tensorLeft_sheafTensor`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
