# Higher direct image acyclicity of an injective module sheaf

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.ModuleSheafInjectiveVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `u : D ⥤ C` be a continuous functor between small sites (one universe `u`), `R` a sheaf of rings on `C` and `I` an injective sheaf of `R`-modules, with underlying abelian sheaf `I_ab`.

- `isZero_rightDerivedPlus_sections_toSheaf` and `isZero_rightDerived_sections_toSheaf_succ`: `H^(q+1)(V, I_ab) = 0` for every object `V` of `C`, in the `ℤ`-indexed and in the `ℕ`-indexed right derived functors of sections. The input is the acyclicity of `I_ab` for sections proved in another file (Tag 0157), converted by Tag 015C and by the comparison of the two indexings.
- `isZero_rightDerived_cohomologyPresheaf_obj_succ` and `isZero_rightDerived_cohomologyPresheaf_succ`: the presheaf `V ↦ H^(q+1)(u(V), I_ab)` on `D` has zero values, hence is zero.
- `isZero_higherDirectImage_toSheaf_succ` (Tag 03FD, for higher direct images): `R^(q+1) f_* I_ab = 0` for the direct image `u.sheafPushforwardContinuous AddCommGrpCat J K`, since `R^(q+1) f_*` is the sheafification of that presheaf (Tag 072W).

The argument uses acyclicity; `I_ab` need not be an injective abelian sheaf.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/ModuleSheafInjectiveVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
