# Coproducts of families with finitely many nonzero terms

Module `StacksCore.CategoryTheory.Limits.Shapes.FiniteProducts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `C` be a category with finite coproducts. If a family `f : J → C` has only finitely many members that are not zero objects, `CategoryTheory.Limits.hasCoproduct_of_finite_not_isZero` gives a coproduct for the entire family. Take the finite coproduct of the nonzero members and use the unique map out of each zero member for its inclusion. The finite coproduct property and uniqueness for maps from zero objects give the universal property.

The index type `J` may be infinite. No zero morphisms on `C` are assumed. The docstring identifies this as the finite-support case of the existence remark after Stacks Project Tag 012Z.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/CategoryTheory/Limits/Shapes/FiniteProducts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
