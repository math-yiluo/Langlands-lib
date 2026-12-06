# Naturality of a comparison of bifunctors

Module `StacksFrontier.CategoryTheory.BifunctorProdMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `L : C ⥤ D`, let `A : C × C ⥤ C` and `B : D × D ⥤ D` be bifunctors, and let `α : A ⋙ L ⟶ L.prod L ⋙ B`. `bifunctor_comparison_naturality`: for `u : P ⟶ P'` and `v : Q ⟶ Q'`, `L.map (A.map (u ×ₘ v)) ≫ α.app (P', Q') = α.app (P, Q) ≫ B.map (L.map u ×ₘ L.map v)`. It is the naturality of `α` at the morphism `u ×ₘ v` of the product category.

The module docstring also announces lemmas splitting a bifunctor applied to a composite, and one on uncurried functors; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/BifunctorProdMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `CategoryTheory.bifunctor_map_comp_both`, `CategoryTheory.bifunctor_map_comp_left`, `CategoryTheory.bifunctor_map_comp_right`, `CategoryTheory.uncurry_map_mkHom_id`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
