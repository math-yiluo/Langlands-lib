# Flat cycles of an acyclic K-flat complex with flat terms

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.KFlat.CyclesOfAnAcyclicKFlatComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of commutative rings on a site with weak sheafification of abelian sheaves and locally bijective weak equivalences. If a complex `K` of `R`-modules is K-flat (`CochainComplex.KFlatBifunctor.KFlat` for the sheaf tensor product), acyclic, and has flat terms, then every cycle sheaf `Z^n = Ker(K^n → K^{n+1})` is flat (`Stacks.SheafOfModules.KFlatCycles.isFlat_kernel_d_of_kFlat_of_acyclic`, Tag 0G7C).

For every module `M` the termwise complex `M ⊗ K^•` is acyclic (`acyclic_sheafTensor_mapHomologicalComplex`): the total complex `Tot(M[0] ⊗ K)` is acyclic by `Stacks.DerivedTensor.RingedSite.acyclic_tensorComplex_of_kFlat_of_acyclic`, and for any bifunctor `F` of abelian categories, acyclicity of `Tot(F(M[0], K))` implies acyclicity of `F(M, K^•)` (`CochainComplex.KFlatBifunctor.acyclic_mapHomologicalComplex_of_acyclic_totalComplex`). An additive functor preserving finite colimits sends the inclusion `Z^n → K^n` to a monomorphism when `K` is exact in degrees `n − 1` and `n` and its image is exact in degree `n − 1` (`mono_map_kernel_ι_of_exactAt`); so `M ⊗ (Z^n → K^n)` is a monomorphism (`mono_sheafTensor_obj_map_kernel_ι`), and by the braiding so is `(Z^n → K^n) ⊗ M` (`mono_sheafTensor_map_kernel_ι_app`). A naturality square, with flatness of `K^n`, then shows that `Z^n ⊗ −` preserves monomorphisms; being right exact, it is exact, which is flatness.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0G7C](https://stacks.math.columbia.edu/tag/0G7C) | `isFlat_kernel_d_of_kFlat_of_acyclic` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/CyclesOfAnAcyclicKFlatComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `CochainComplex.KFlatBifunctor.rowComplex_flip_eq`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
