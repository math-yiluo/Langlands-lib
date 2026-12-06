# Restriction of sheaves of modules to an open

Module `StacksFrontier.Algebra.Homology.StrictlyPerfectRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Along an open embedding `f : Z ⟶ Y`, `Stacks.SheafOfModules.restrictSheafOfRings` restricts a sheaf of rings by assigning to an open `V` of `Z` its sections over the image open `f(V)` in `Y`. Restriction of module sheaves, `Stacks.SheafOfModules.restrictSheafOfModules`, is the pushforward along this functor on opens with the identity ring comparison; the resulting functor is additive.

For an open `U` of a ringed space `X`, `StrictlyPerfect.restrictModules` specializes this functor to modules over the restricted structure sheaf. `StrictlyPerfect.restrictComplex` applies it termwise to integer-indexed cochain complexes.

`Stacks.PresheafOfModules.sectionOfTop` builds a section of a presheaf of modules on a space from an element over the whole space, by restricting it to each open. Every section is determined by its value over the whole space (`Stacks.PresheafOfModules.sections_ext_top`).

The module docstring also announces the local lifting of sections through epimorphisms and of maps out of direct summands of finite free modules; none of this is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/StrictlyPerfectRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 10 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.app_map_eq_of_app_eq`, `Stacks.SheafOfModules.exists_mem_exists_preimage_of_epi`, `Stacks.SheafOfModules.exists_mem_forall_exists_preimage_of_epi`, `Stacks.SheafOfModules.exists_restrict_lift_of_retract`, `Stacks.SheafOfModules.exists_restrict_lift_unit`, `StrictlyPerfect.exists_local_lift_of_isDirectSummandOfFiniteFree`, `StrictlyPerfect.restrictModules_obj_structureModule`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
