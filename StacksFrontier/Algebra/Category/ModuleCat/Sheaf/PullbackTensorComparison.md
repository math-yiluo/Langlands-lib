# The comparison map `f^*(A ⊗ B) ⟶ f^*A ⊗ f^*B` on ringed spaces

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)` be a morphism of ringed spaces and `A`, `B` sheaves of `𝒪_Y`-modules. Tag 01CD says `f^*(A ⊗_{𝒪_Y} B) ≅ f^*A ⊗_{𝒪_X} f^*B`. This file constructs the canonical comparison morphism in that direction, shows it is natural in both arguments, computes it on pure tensors of local sections and shows that this computation characterizes it.

## Main definitions and results

All names are in `Stacks.RingedSpace`.

- `structureRingSheaf X`: the structure sheaf as a sheaf of rings; `pullbackFunctor`, `pushforwardFunctor`, `pullbackAdjunction` are the ringed-space `f^*`, `f_*` and `f^* ⊣ f_*` (`RingedSpaceModuleAdjunction.modulePullback` and its companions) over it.
- `pullbackUnit`: a local section of `A` over `U` carried to a section of `f^*A` over `f⁻¹U` by the unit of `f^* ⊣ f_*`; it is additive, semilinear along `sharp` (the ring map `𝒪_Y(U) → 𝒪_X(f⁻¹U)`), compatible with restriction and natural. By `homEquiv_val_app`, the transpose of any `g : f^*M ⟶ N` is, on sections, `g` after `pullbackUnit`.
- `comparisonApp`, `comparisonBilinear`: the bilinear map `(x, y) ↦ η x ⊗ η y` on local sections, and its descent to the objectwise tensor product of presheaves.
- `comparisonTranspose : A ⊗ B ⟶ f_*(f^*A ⊗ f^*B)` and `comparison : f^*(A ⊗ B) ⟶ f^*A ⊗ f^*B`, its adjoint transpose.
- `comparison_homEquiv_unit_tmul`: the transpose of `comparison` sends the sheafification-unit image of `x ⊗ y` to the image of `η x ⊗ η y`.
- `comparison_unique`: any morphism `f^*(A ⊗ B) ⟶ f^*A ⊗ f^*B` whose transpose behaves this way on pure tensors equals `comparison`.
- `comparisonTranspose_naturality` and `comparisonNatTrans`: the comparison as a natural transformation of bifunctors on pairs `(A, B)`.
- `comparisonIso`: the comparison as an isomorphism of bifunctors.

The tensor product throughout is `Stacks.SheafOfModules.Tensor.sheafTensor`, the sheafification of the objectwise tensor product.

## Proof

A morphism `A ⊗ B ⟶ f_*(f^*A ⊗ f^*B)` is given by a bilinear map on local sections, built from `pullbackUnit`. Uniqueness and naturality are checked on pure tensors.

## Points to watch

- `comparisonIso` takes as an instance hypothesis that every component of `comparisonNatTrans` is an isomorphism, which is the substance of Tag 01CD. Invertibility is not proved here.
- Everything is stated for `RingedSpace.{u, u}` and sheaves of modules in the same universe.
- The module docstring also lists additivity of the pullback functor and a restatement of `comparison_homEquiv_unit_tmul` over `structureSheafRing`; neither is in the file.

## References

Tags 01CD and 0GMW are cited in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackTensorComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 38 declarations of the source file 31 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.RingedSpace.comparisonBilinear_tmul`, `Stacks.RingedSpace.comparisonIso_hom`, `Stacks.RingedSpace.comparisonNatTrans_app`, `Stacks.RingedSpace.comparisonNatTrans_homEquiv_unit_tmul`, `Stacks.RingedSpace.pullbackFunctor_additive`, `Stacks.RingedSpace.structureRingSheaf_eq_ringSheaf`, `Stacks.RingedSpace.tensorSheaf_obj_val`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
