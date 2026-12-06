# Pullback commutes with tensor products of module sheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)` be a morphism of ringed spaces and `A`, `B` sheaves of `𝒪_Y`-modules. The canonical comparison `f^*(A ⊗_{𝒪_Y} B) ⟶ f^*A ⊗_{𝒪_X} f^*B` (`Stacks.RingedSpace.comparison`, built in `PullbackTensorComparison`) is shown here to be an isomorphism, which yields `f^*(− ⊗ −) ≅ f^*(−) ⊗ f^*(−)` naturally in both module sheaves.

## Main results

All names are in `Stacks.RingedSpace`.

- `comparison_isIso`: the comparison `f^*(A ⊗ B) ⟶ f^*A ⊗ f^*B` is an isomorphism.
- `comparisonNatTrans_app_isIso` (an instance) and `comparisonNatTrans_isIso`: the components of `comparisonNatTrans` are isomorphisms, and so is the natural transformation. This discharges the hypothesis under which `comparisonIso` was stated.
- `comparisonBifunctorIso`: the isomorphism of bifunctors `f^*(− ⊗ −) ≅ f^*(−) ⊗ f^*(−)`; it is obtained by bundling `comparisonNatTrans` once its components are known to be invertible.
- `comparison_pullbackUnit_unit_tmul` computes the comparison after the pullback unit on the sheafification-unit image of a pure tensor: it gives the sheafification-unit image of the tensor of the pullback-unit images of the two factors.

Supporting declarations: `pullbackStalkEquiv` (the stalk `(f^*A)_x ≃ 𝒪_{X,x} ⊗_{𝒪_{Y,f x}} A_{f x}`, with its value on germs in `pullbackStalkEquiv_germ`), `stalkComparisonEquiv` (a linear equivalence between the two stalks of the comparison), `comparisonStalkMap_eq` (it equals the stalk map of the comparison), and two extensionality lemmas, `linearMap_ext_of_baseChange_generators` (maps out of `S ⊗_R M` are determined on `1 ⊗ m`) and `addHom_ext_of_tensor_germ` (maps out of a stalk of `A ⊗ B` are determined on germs of pure tensors).

## Proof

Invertibility is checked on stalks. With `R = 𝒪_{Y,f x}` and `S = 𝒪_{X,x}`, the chain `(f^*(A ⊗ B))_x ≃ S ⊗_R (A_{f x} ⊗_R B_{f x}) ≃ (S ⊗_R A_{f x}) ⊗_S (S ⊗_R B_{f x}) ≃ (f^*A ⊗ f^*B)_x` uses the stalk of a pullback (`RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv`, with its formula on germs), the stalk of a tensor product (`tensorStalkIso`) and `distribBaseChange`. It is matched with the stalk map of the comparison on `1 ⊗ (germ of a pure tensor)`, where `comparisonStalkMap_germ` computes the stalk map from `comparison_pullbackUnit_unit_tmul` and `stalkComparisonEquiv_germ` computes the chain from the germ formulas of its factors. Finally `ExtensionByZeroModules.isIso_of_stalk_isIso` turns a stalkwise isomorphism into an isomorphism.

## Points to watch

- `pullbackStalkEquiv` is obtained by `choose` from an existence statement and transported (`transportBaseChangeEquiv`) from Mathlib's module structure on a stalk to the library's `stalkModule`; only its germ formula is used, and naturality is not needed because the comparison is already natural.
- Ringed spaces are `RingedSpace.{u, u}`, with modules in the same universe; the tensor product is the library's `Stacks.SheafOfModules.Tensor.sheafTensor`.

## References

Tags 01CB and 0098 for the stalk computations.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CD](https://stacks.math.columbia.edu/tag/01CD) | `comparisonBifunctorIso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackTensorComparisonIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 21 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.RingedSpace.comparisonBifunctorIso_hom`, `Stacks.RingedSpace.comparisonBifunctorIso_hom_homEquiv_unit_tmul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
