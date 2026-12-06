# Sheafification commutes with the tensor product

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let a : O ⟶ O⁺ be a locally injective and locally surjective map from a commutative ring presheaf to a commutative ring sheaf. Assume the site admits forgetting commutativity of ring sheaves and has weak sheafification of abelian groups, with locally bijective weak equivalences, in the two module universes and their maximum. The tensor `sheafTensor` is the sheafification of the objectwise tensor of the underlying module presheaves. The isomorphism `sheafificationTensorIso` identifies `F⁺ ⊗_{O⁺} G⁺` with `(F ⊗_O G)⁺`, naturally in both presheaves. By `sheafificationTensorIso_hom_unit_tmul`, the image of the tensor of the two unit images maps to the unit image of the original pure tensor.

The comparison maps are obtained from the tensor and sheafification universal properties. For the map from the tensor of sheafifications to the sheafified tensor, extend a bilinear map one variable at a time along the units; `ofRestrictScalars` checks bilinearity over O⁺ since scalars lift locally along a and the target is separated. The composites are identities by checking the pure tensors from the presheaves, and the same test proves naturality. In particular `isIso_sheafification_tensor_units` shows that the tensor of the two adjunction units becomes invertible after sheafification.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CA](https://stacks.math.columbia.edu/tag/01CA) | `sheafTensor` | the section's definition of the tensor product sheaf `F ⊗_O G = (F ⊗_{p, O} G)^#`, the sheafification of the tensor product presheaf; over an arbitrary site, the ringed-space case being the site of opens of `X` |
| [0GMW](https://stacks.math.columbia.edu/tag/0GMW) | `sheafificationTensorIso` |  |
| [0GMW](https://stacks.math.columbia.edu/tag/0GMW) | `sheafificationTensorIso_hom_unit_tmul` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafificationTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 69 declarations of the source file 66 are kept. The 3 left out are not needed by the results for which the extract is made: `PresheafOfModules.restrictScalars_restrictₛₗ_apply`, `PresheafOfModules.sheafificationAdjunction_unit_app_eq`, `Stacks.BilinearMap.appLarger_apply`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `PresheafOfModules.sheafification_hom_ext` is `PresheafOfModules.stacks_sheafification_hom_ext` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
