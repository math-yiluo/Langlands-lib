# Vanishing of the image of a finite biproduct

Module `StacksFrontier.CategoryTheory.Limits.BiproductMatrixFunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`CategoryTheory.Functor.isZero_obj_biproduct`: let `F : C ⥤ D` be an additive functor between preadditive categories, C with finite biproducts, and let `f : J → C` be a family indexed by a finite type. If `F.obj (f j)` is a zero object for every j, then so is `F.obj (⨁ f)`. The proof passes through the comparison isomorphism `F.mapBiproduct f` with the biproduct of the values and checks, summand by summand, that its identity is zero.

The module docstring also announces that F carries a matrix of morphisms between biproducts to the matrix of its values, and the composition of a matrix with a diagonal morphism; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Limits/BiproductMatrixFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.mapBiproduct_inv_map_matrix`, `CategoryTheory.Limits.biproduct.map_comp_matrix`, `CategoryTheory.Limits.biproduct.matrix_comp_map`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
