# Tensor products of quasi-coherent sheaves on ringed spaces

Module `StacksFrontier.CategoryTheory.Sites.Modules.TensorProduct.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed space `X : RingedSpace.{u, u}`, the tensor product of two quasi-coherent sheaves of modules (Mathlib's `SheafOfModules.IsQuasicoherent`) is quasi-coherent: `tensor_isQC`, registered as the instance `tensorSheaf_isQuasicoherent`. The tensor product is `Stacks.SheafOfModules.Tensor.sheafTensor`, the sheafification of the sectionwise tensor product.

- `freeTensorIso`: on a site with `UnivLE.{max v u, w}`, `HasWeakSheafify`, `HasSheafify` and `J.WEqualsLocallyBijective` for abelian groups and `J.HasSheafCompose (forget₂ CommRingCat RingCat)`, the tensor product of the free sheaves on `I` and `K` is the free sheaf on `I × K`, since tensoring preserves coproducts and the unit tensors with a module to give that module.
- `tensorPresentation`: presentations of `F` and `G` give a presentation of `F ⊗ G`, with pairs of generators and with relations from each presentation paired with the generators of the other, by exactness of the tensored presentations.
- `tensorRestrictionIso`: the restriction to an open `U` of `F ⊗ G` is the tensor product on `U` of the restrictions. Its inverse `tensorRestrictionMap` is obtained by the sheafification adjunction from `tensorRestrictionPresheafHom`, the restricted sheafification unit composed with the pointwise identifications `tensorPresheafRestrictionIso` and `tensorSheafRestrictionValIso` (restriction is `presheafModuleRestriction`); `toSheafify_tensorRestrictionMap` is its defining property, and `isIso_tensorRestrictionMap` shows it is an isomorphism by local bijectivity.

For the main result, the two covers carrying local presentations are refined by pairwise intersections; on each intersection both presentations are restricted, combined by `tensorPresentation`, and transported along `tensorRestrictionIso`.

The module docstring also lists a lemma reading the inverse of `tensorRestrictionIso` on sections coming from the presheaf tensor product; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CE](https://stacks.math.columbia.edu/tag/01CE) | `tensorSheaf_isQuasicoherent` | tensor_quasicoherent |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/TensorProduct/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 14 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.tensorRestrictionIso_inv`, `AlgebraicGeometry.tensorRestrictionIso_inv_val_app_toSheafify`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
