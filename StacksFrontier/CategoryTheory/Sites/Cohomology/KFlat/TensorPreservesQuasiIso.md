# Tensoring with a K-flat complex preserves quasi-isomorphisms

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.KFlat.TensorPreservesQuasiIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of commutative rings on a site, with `HasSheafify J AddCommGrpCat` and `J.WEqualsLocallyBijective AddCommGrpCat`, the sheaf tensor product additive in each variable, and every pair of complexes of `𝒪`-modules admitting a total tensor complex. Let `K` be a K-flat complex (`IsKFlat R K`).

- `IsKFlat.quasiIso_le_inverseImage` (Tag 06YA): the functor `F ↦ Tot(F ⊗ K)` of the homotopy category `K(Mod(𝒪))` (`bifunctorPhiR`) carries quasi-isomorphisms to quasi-isomorphisms, stated as a containment of morphism properties. `IsKFlat.tensorRight_preserves_quasiIso` is the same statement; `IsKFlat.tensorLeft_preserves_quasiIso` is the one for `F ↦ Tot(K ⊗ F)` (`bifunctorPhi`).
- `IsKFlat.quasiIso_tensorComplex_map_app` and `IsKFlat.quasiIso_tensorComplex_obj_map` (Tag 06YP): for a quasi-isomorphism `f` of complexes, `Tot(f ⊗ 1_K)` and `Tot(1_K ⊗ f)` are quasi-isomorphisms.

The quasi-isomorphisms of `K(Mod(𝒪))` are the class `trW` of the acyclic subcategory; a triangulated functor sending acyclic complexes to acyclic complexes preserves this class (private `quasiIso_le_inverseImage_of_acyclic`). The functors are triangulated by Tag 06YM, and they preserve acyclicity by K-flatness, on the left by `IsKFlat.acyclic_tensor_left`. The statements on complexes follow through the factorisation isomorphisms of `bifunctorPhiR` and `bifunctorPhi` and `HomotopyCategory.quotient_map_mem_quasiIso_iff`.

The module docstrings also announce a complex-level statement through a right tensor complex and versions in the `mapBifunctorMap` spelling, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06YA](https://stacks.math.columbia.edu/tag/06YA) | `IsKFlat.quasiIso_le_inverseImage` | on the homotopy category, as the tag states it |
| [06YP](https://stacks.math.columbia.edu/tag/06YP) | `IsKFlat.tensorRight_preserves_quasiIso` | the K-flat complex as right tensor factor |
| [06YP](https://stacks.math.columbia.edu/tag/06YP) | `IsKFlat.tensorLeft_preserves_quasiIso` | the K-flat complex as left tensor factor |
| [06YP](https://stacks.math.columbia.edu/tag/06YP) | `IsKFlat.quasiIso_tensorComplex_map_app` | for complexes, the K-flat complex as right tensor factor |
| [06YP](https://stacks.math.columbia.edu/tag/06YP) | `IsKFlat.quasiIso_tensorComplex_obj_map` | for complexes, the K-flat complex as left tensor factor |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/TensorPreservesQuasiIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 6 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.IsKFlat.quasiIso_mapBifunctorMap_id_left`, `Stacks.SheafOfModules.IsKFlat.quasiIso_mapBifunctorMap_id_right`, `Stacks.SheafOfModules.IsKFlat.quasiIso_rightTensorComplex_map`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
