# The tensor product of K-flat complexes is K-flat

Module `StacksFrontier.Topology.Sheaves.Cohomology.KFlat.TensorProduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of commutative rings, in universe w, on a site (C, J) with C : Type u and morphisms in universe v, and assume weak sheafification of abelian sheaves with W equal to the locally bijective morphisms. The tensor product of R-modules is `Tensor.sheafTensor`, the sheafification of the sectionwise tensor product.

## Main results

- `Stacks.SheafOfModules.kFlat_tensorComplex` (Tag 079R): if K and L are K-flat complexes of R-modules (`IsKFlat`), so is the total complex Tot(K ⊗_R L). It also assumes that the tensor product is additive in each variable and that the total tensor complexes exist. For an acyclic F, Tot(F ⊗ K) is acyclic, hence so is Tot(Tot(F ⊗ K) ⊗ L), and the associator for total complexes of a bifunctor identifies this with Tot(F ⊗ Tot(K ⊗ L)).
- `sheafTensorAssociator` (equal to `sheafTensorAssociatorAux`) is the associativity isomorphism (A ⊗ B) ⊗ C ≅ A ⊗ (B ⊗ C) for sheaves of R-modules, as an isomorphism of trifunctors. It is the associator `presheafTensorAssocNatIso` of presheaves of modules transported through sheafification, viewed as a localization at `sheafificationW` (the morphisms of presheaves of modules that are local isomorphisms).
- `sheafTensorSheafifyIso P Q`: the sheafification of the sectionwise tensor product of presheaves P and Q is the sheaf tensor product of their sheafifications; it is natural in Q (`sheafTensorSheafifyNatIso`) and in P (`sheafTensorSheafifyIso_naturality_left`), with `sheafTensorSheafifyIso_hom` giving its forward map. `sheafTensorLifting₂` packages it as the statement that `sheafTensor` is the localization of the presheaf tensor bifunctor. `tensorHomMod_naturality_left` and `tensorHomMod_naturality_right` are the naturality steps.
- `sheafTensorMod_obj_preservesColimits` and `sheafTensorMod_flip_obj_preservesColimits`: tensoring with a fixed module on either side preserves colimits over index categories with objects in universe w and morphisms in universe 0 (`PreservesColimitsOfSize.{0, w}`); `sheafTensor_obj_preservesSmallestColimits` and `sheafTensor_flip_obj_preservesSmallestColimits` restrict this to index categories in universe 0. The right-hand version uses `sheafTensorMod_flipIso`, which comes from the symmetry `tensorCommIso` of the presheaf tensor product.

## Watch for

The site hypothesis `J.HasSheafCompose (forget₂ CommRingCat RingCat)` is assumed throughout except in the four colimit lemmas and the two `tensorHomMod_naturality` lemmas. The docstrings cite Tag 05NB for the colimit statements.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [079R](https://stacks.math.columbia.edu/tag/079R) | `kFlat_tensorComplex` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 4.1.5 | `sheafTensorMod_obj_preservesColimits` | partial, tensor product |
| EGA | 0 4.1.5 | `sheafTensorMod_flip_obj_preservesColimits` | partial, tensor product |
| EGA | 0 4.1.5 | `sheafTensor_obj_preservesSmallestColimits` | partial, tensor product |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/KFlat/TensorProduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 19 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.W_presheafTensorRightMod`, `Stacks.SheafOfModules.W_tensorHomMod_id_right`, `Stacks.SheafOfModules.sheafifyMod_inverts_presheafTensorLeft`, `Stacks.SheafOfModules.sheafifyMod_inverts_tensorHomMod_id_left`, `Stacks.SheafOfModules.sheafifyMod_map_isIso_iff_W`, `Stacks.SheafOfModules.sheafifyMod_map_tensorHomMod_isIso`, `Stacks.SheafOfModules.tensorHomMod_factor`.
- 7 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
