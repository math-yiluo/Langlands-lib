# Base change of a restriction map

Module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.CartesianRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a presheaf of commutative rings on a category `C` and `M` a presheaf of modules over `R`. For `f : X ⟶ Y` in `Cᵒᵖ`, `Stacks.PresheafOfModules.restrictionBaseChange` is the `R(Y)`-linear map `R(Y) ⊗[R(X)] M(X) ⟶ M(Y)` adjoint to restriction of sections along `f`. The unit of the scalar adjunction gives the formula on `1 ⊗ x` (`restrictionBaseChange_one_tmul`); linearity gives `a ⊗ x ↦ a • M.map f x` (`restrictionBaseChange_tmul`).

If this comparison is an isomorphism, `restrictionTensorEquiv` takes its underlying equivalence of types, with the tensor-product algebra map supplied explicitly and required to equal `R.map f`. The pure-tensor formula (`restrictionTensorEquiv_tmul`) and additivity (`restrictionTensorEquiv_add`) are inherited from the comparison. The module docstring also announces naturality of the comparison and its stability under isomorphisms and colimits and for the structure presheaf; these are not in this file.

References: Stacks Project, Tags 0H04 and 03DX.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Presheaf/CartesianRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 6 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.PresheafOfModules.isIso_restrictionBaseChange_colimit`, `Stacks.PresheafOfModules.isIso_restrictionBaseChange_largeUnit`, `Stacks.PresheafOfModules.isIso_restrictionBaseChange_of_iso`, `Stacks.PresheafOfModules.largeUnit`, `Stacks.PresheafOfModules.largeUnitBaseChangeEquiv`, `Stacks.PresheafOfModules.largeUnitBaseChangeEquiv_tmul`, `Stacks.PresheafOfModules.restrictionBaseChangeNatTrans`, `Stacks.PresheafOfModules.restrictionBaseChange_naturality`, `Stacks.PresheafOfModules.restrictionTensorEquiv_zero`.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
