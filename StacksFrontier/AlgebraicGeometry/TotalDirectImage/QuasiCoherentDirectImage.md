# Unbounded derived direct image preserves quasi-coherent cohomology

Module `StacksFrontier.AlgebraicGeometry.TotalDirectImage.QuasiCoherentDirectImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.isQuasicoherent_derivedPushforward` (Tag 08D5, part (1)): let f : X → S be quasi-compact and quasi-separated and E an object of `QuasicoherentDerivedCategory X`, an object of the unbounded derived category D(𝒪_X) with quasi-coherent cohomology sheaves. Then every cohomology sheaf of the unbounded derived direct image Rf_*E is quasi-coherent. The proof applies the reduction `isQuasicoherent_derivedPushforward_of_compactTarget` (quasi-coherence is local on S and Rf_* commutes with restriction to opens) to `preservesQuasicoherentOnCompactTarget`, the case of a quasi-compact target; both come from other files.

The module docstring describes the three steps of the quasi-compact case and announces the intermediate results for them; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08D5](https://stacks.math.columbia.edu/tag/08D5) | `isQuasicoherent_derivedPushforward` | quasi_coherent_direct_image |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TotalDirectImage/QuasiCoherentDirectImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.derivedCategoryB_derivedPushforward_of_compactSpace`, `AlgebraicGeometry.derivedCategoryB_derivedPushforward_singleFunctor_obj`, `AlgebraicGeometry.isGE_derivedPushforward_obj_modules`, `Stacks.SmallDerivedCategory.derivedCategoryB_obj_of_isGE`, `Stacks.SmallDerivedCategory.derivedCategoryB_obj_of_isGE_of_isLE`, `Stacks.SmallDerivedCategory.derivedCategoryB_obj_of_isGE_of_isLE_self`, `Stacks.SmallDerivedCategory.derivedCategoryB_obj_of_isLE_bound`.
- 5 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
