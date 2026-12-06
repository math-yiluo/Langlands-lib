# Range tests for Mittag-Leffler systems of modules

Module `StacksFrontier.CategoryTheory.Abelian.InverseSystemModuleCat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an inverse system `F : ℕᵒᵖ ⥤ ModuleCat A` over a ring `A`, `subobjectModule_transitionImage` says that the lattice isomorphism `ModuleCat.subobjectModule` sends the transition image `transitionImage F i k h` to the range of the linear transition map `F(k) → F(i)`. Equality of those ranges is thus equality of transition images.

`isMittagLefflerCategorical_of_forall_exists_range_eq` obtains `IsMittagLefflerCategorical F` (Stacks, Tag 02N0) from eventual equality, for each `i`, of the ranges into `F(i)`. `isMittagLefflerCategorical_of_range_eq_of_le` takes explicit bounds `b i ≥ i` with every range from `k ≥ b i` equal to the one from `b i`, and `isMittagLefflerCategorical_of_range_eq_submodule` takes instead a family `N i` of submodules equal to every range from `k ≥ b i`. No transition map needs to be surjective.

Only this direction is in the file: the module docstring also announces the converse and a comparison with the Mittag-Leffler condition for the underlying system of sets, which are not.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Abelian/InverseSystemModuleCat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 5 are kept. The 4 left out are not needed by the results for which the extract is made: `IsMittagLefflerCategorical.exists_range_eq`, `hom_map_homOfLE_comp`, `isMittagLefflerCategorical_of_isMittagLeffler_forget`, `isMittagLeffler_forget_of_isMittagLefflerCategorical`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
