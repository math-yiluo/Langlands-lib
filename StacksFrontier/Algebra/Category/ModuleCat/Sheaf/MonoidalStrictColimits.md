# Whiskering for the strict tensor product of module sheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalStrictColimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of commutative rings `R` on a site `(C, J)`, `Stacks.SheafOfModules.Strict.Mod` denotes the category of sheaves of modules over its underlying ring sheaf. The lemma `isSheaf_ringSheaf` gives the sheaf condition in the form used by the strict monoidal structure.

For a morphism `g : A ⟶ B` and a module sheaf `D`, `whiskerLeft_eq_sheafTensor` identifies the strict map `D ⊗ g` with the sheaf tensor bifunctor applied to `g` in the second variable. The lemma `whiskerRight_eq_sheafTensor` makes the same identification for `g ⊗ D`. Both proofs express whiskering as tensoring with an identity and use the comparison isomorphisms to identify the resulting maps with sheafifications of presheaf whiskerings.

The comparisons assume weak sheafification of abelian groups and `J.WEqualsLocallyBijective AddCommGrpCat` at universe `max u v` for `C : Type u` with `Category.{v} C`; `R` takes values in `CommRingCat.{max u v}` and the modules lie in the same universe. The module docstring also announces bilinearity, preservation of colimits and the monoidal structure on complexes; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/MonoidalStrictColimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 4 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.Strict.hasGoodTensorTensor₂₃`, `Stacks.SheafOfModules.Strict.hasGoodTensor₁₂Tensor`, `Stacks.SheafOfModules.Strict.hasTensor₄ObjExt`, `Stacks.SheafOfModules.Strict.monoidalCategoryCochainComplex`, `Stacks.SheafOfModules.Strict.monoidalPreadditiveRingSheaf`, `Stacks.SheafOfModules.Strict.preservesColimit_tensorLeft`, `Stacks.SheafOfModules.Strict.preservesColimit_tensorRight`, `Stacks.SheafOfModules.Strict.tensorLeftIsoSheafTensor`, `Stacks.SheafOfModules.Strict.tensorRightIsoSheafTensor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
