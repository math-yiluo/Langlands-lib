# Unitors of the monoidal structure for the sheaf tensor product

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalSheafTensorUnitors`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of commutative rings on `(C,J)`, with rings and modules in universe `max u v` for `C : Type u` and `Category.{v} C`. Assume weak sheafification of abelian groups and `J.WEqualsLocallyBijective AddCommGrpCat` in that universe.

The lemmas `SheafOfModules.leftUnitor_sheafTensor_eq` and `SheafOfModules.rightUnitor_sheafTensor_eq` identify the forward maps of the unitors in `monoidalCategorySheafTensor R` with the unitors `Stacks.SheafOfModules.tensorSheafUnitLeftIso` and `Stacks.SheafOfModules.tensorSheafUnitRightIso` of the sheaf tensor product, given on local sections by `r ⊗ x ↦ r • x` and `x ⊗ r ↦ r • x`. The corresponding `leftUnitor_sheafTensor_eq_iso` and `rightUnitor_sheafTensor_eq_iso` give equality of isomorphisms. The forward-map equalities are specialized to `RingedSpace.{w,w}` with modules in universe `w` as `Stacks.RingedSpace.leftUnitor_sheafTensor_eq` and `Stacks.RingedSpace.rightUnitor_sheafTensor_eq`.

The lemmas `leftUnitor_sheafifyMod` and `rightUnitor_sheafifyMod` express the localized unitors on a sheafified presheaf as a tensor comparison followed by the sheafified presheaf unitor. To compare with the desired maps one precomposes with an isomorphism obtained by tensoring the sheafification counit, computes both composites by those formulas, then cancels that isomorphism and applies the unit comparison.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/MonoidalSheafTensorUnitors.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
