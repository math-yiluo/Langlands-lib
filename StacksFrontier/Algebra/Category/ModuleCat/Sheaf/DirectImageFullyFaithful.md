# Full faithfulness of direct image of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImageFullyFaithful`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : C ⥤ D` be fully faithful and `R` a presheaf of rings on `D`. The counit from the restriction of the direct image of an `f.op ⋙ R`-module presheaf `N` to `N` is invertible (`PresheafOfModules.isIso_directImageModuleCounit`). Over `x ∈ Cᵒᵖ`, each structured arrow `f.op.obj x ⟶ f.op.obj y` lifts uniquely to an arrow `x ⟶ y` (`PresheafOfModules.ffIndexHom`). The inverse counit `PresheafOfModules.ffDirectImageCounitInv` restricts a section along those lifts. Evaluation at the identity recovers the section, and compatibility with the arrow out of the identity index recovers every component of the family.

Consequently `PresheafOfModules.fullyFaithfulDirectImage` gives full faithfulness of the right adjoint. If `f` is also continuous and cocontinuous for the given topologies and the coefficient presheaf on `D` is a sheaf, `SheafOfModules.full_directImage` and `SheafOfModules.faithful_directImage` give the corresponding statements for sheaves of modules. The proof uses the equality with presheaf direct image after forgetting the sheaf condition (`SheafOfModules.directImage_comp_forget`), and full faithfulness of the forgetful functors.

The module docstring also lists restriction of scalars along an isomorphism as an equivalence, the counit isomorphism on sheaves of modules, and the invertibility of the unit of any left adjoint of restriction; none of these is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DirectImageFullyFaithful.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 12 are kept. The 8 left out are not needed by the results for which the extract is made: `SheafOfModules.isIso_pushforward0DirectImageAdjunction_counit`, `SheafOfModules.isIso_unit_of_isIso_coefficient`, `SheafOfModules.isIso_unit_of_pushforward₀`, `SheafOfModules.pushforward_eq_pushforward₀_comp_restrictScalars`, `Stacks.SheafOfModules.RestrictScalars.compIso`, `Stacks.SheafOfModules.RestrictScalars.equivalence`, `Stacks.SheafOfModules.RestrictScalars.isEquivalence`, `Stacks.SheafOfModules.RestrictScalars.presheafCompIso`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
