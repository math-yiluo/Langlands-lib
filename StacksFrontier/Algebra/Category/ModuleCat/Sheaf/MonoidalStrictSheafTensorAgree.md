# Associator and whiskering comparisons for the sheaf tensor product

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalStrictSheafTensorAgree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of commutative rings `R` on a site `(C, J)`, the strict monoidal structure `Stacks.SheafOfModules.Strict.monoidalCategory` and `SheafOfModules.monoidalCategorySheafTensor R` both use the tensor product sheaf of Stacks Tag 01CA; `R` is valued in `CommRingCat.{max u v}` and the modules lie in the same universe. Under weak sheafification of abelian groups and `J.WEqualsLocallyBijective AddCommGrpCat` in universe `max u v` for `C : Type u` with `Category.{v} C`, `SheafOfModules.associator_eq_strict` identifies their associator isomorphisms for any three module sheaves. The proof identifies the forward map on each side with the localized associator conjugated by the same comparison isomorphisms.

For a ringed space `Z : RingedSpace.{u, u}` and module sheaves in universe `u`, `Stacks.RingedSpace.associator_eq_strict` gives equality of the forward associator maps with the strict structure written as `Stacks.PullbackGradedAlgebra.monoidalCategory Z`. In that setting `Stacks.RingedSpace.whiskerLeft_eq_strict` and `Stacks.RingedSpace.whiskerRight_eq_strict` identify the whiskerings `A ◁ w` and `v ▷ B` in the two structures; both follow from `Stacks.SheafOfModules.Strict.whiskerLeft_eq_sheafTensor` and `whiskerRight_eq_sheafTensor`, by which the strict whiskerings are the maps of the sheaf tensor bifunctor.

The module docstring also announces comparisons of the unitors, of the tensor products and units, and of the whiskerings on a general site, and monoidality of the identity functor between the two structures; none of these is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/MonoidalStrictSheafTensorAgree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 4 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
