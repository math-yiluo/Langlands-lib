# Changing the model of a derived subcategory

Module `StacksFrontier.Algebra.Homology.DerivedCategory.SerreSubcategoryModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For two choices of derived category of the same abelian category, `modelHomologyFunctorIso` identifies cohomology after the comparison equivalence with cohomology before transport. Both functors descend the same cohomology functor of complexes, so the natural isomorphism follows from uniqueness along localization.

For an isomorphism-closed class B, an object therefore satisfies the condition that all cohomology objects belong to B if and only if its image does (`derivedCategoryB_modelEquiv_functor_obj_iff`). Restricting the model equivalence gives `derivedCategoryBModelEquiv`, an equivalence of these full subcategories; its functor is additive by the theorem `derivedCategoryBModelEquiv_functor_additive`, which is not an instance. The models of the ambient derived category are named independently and can have different morphism universes.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/SerreSubcategoryModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
