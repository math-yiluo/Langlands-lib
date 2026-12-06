# The stalk criterion for K-flatness

Module `StacksFrontier.Topology.Sheaves.Cohomology.KFlat.StalkCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space and R a sheaf of commutative rings on it, with one universe u. The main result, `Stacks.SheafOfModules.KFlatStalkCriterion.kFlat_iff_stalkwise` (Tag 06YB), says that a complex K of R-modules is K-flat (`Stacks.SheafOfModules.KFlat R K`: Tot(F ⊗_R K) is acyclic for every acyclic complex F) if and only if it is `KFlatStalkwise`: for every point x the complex of stalks Kₓ is a K-flat complex of modules over the stalk ring R_x (Tag 06XZ).

## Proof

Both directions rest on `stalkTensorComplexIso R x K L`, an isomorphism between the stalk complex at x of Tot(K ⊗ L) and Tot(Kₓ ⊗ Lₓ). If K is stalkwise K-flat and F is acyclic, then Fₓ is acyclic at every point, so Tot(Fₓ ⊗ Kₓ) is, and acyclicity of Tot(F ⊗ K) is tested at the stalks. Conversely, an acyclic complex M of R_x-modules gives the skyscraper complex at x, acyclic because the skyscraper functor is exact; Tot of its tensor product with K is acyclic, and its stalk at x is Tot(M ⊗ Kₓ) by `stalkComplexSkyscraperIso`, which identifies the stalk at x of the skyscraper complex with M.

## The stalk of a tensor product

`stalkTensorComplexIso` is the general comparison `stalkTotalComplexIso` of total complexes fed with `stalkTensorIso Y x F G`: for a ringed space Y, a point x and O_Y-modules F, G, an isomorphism of modules over the stalk ring between (F ⊗ G)ₓ and Fₓ ⊗ Gₓ (Tag 01CB). It comes from `Stacks.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso`, which is stated over the stalk of the structure sheaf taken in commutative rings, while the stalk functor of modules works over the stalk taken in rings. The two rings are isomorphic: `toCommStalkRing` and `ofCommStalkRing` are the mutually inverse maps, `stalkSMul_eq` shows that the two actions on a module stalk agree, and `stalkSemilinearId`, `stalkTensorRingEquiv` and `stalkTensorLinearEquiv` transport the tensor product from one base ring to the other. `stalkTensorIso_naturality_left` and `stalkTensorIso_naturality_right` show that the comparison is natural in each variable; `tensorSheafMap_eq`, `sheafTensor_map_app_eq`, `sheafTensor_obj_map_eq`, `whiskerLeft_eq`, `whiskerRight_eq`, `stalkMapL_id` and `stalkTensorRingEquiv_map` serve that proof.

## Watch for

The comparison is proved for a ringed space and applied to R through the ringed space it defines. The instances `monoidalCategoryStructPresheafOfModules`, `monoidalStalkModuleCat` and `monoidalPreadditiveStalkModuleCat` restate Mathlib's monoidal structures at the spellings used here, where instance search does not find them; they add no mathematics.

The docstring also cites Tags 01AG (exactness on stalks) and 06YN (K-flatness on a ringed site).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06YB](https://stacks.math.columbia.edu/tag/06YB) | `kFlat_iff_stalkwise` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/KFlat/StalkCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
