# Retracts of finite free module sheaves

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.FlatFinitelyPresentedSummands`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of rings on a site admitting weak sheafification of abelian groups with `WEqualsLocallyBijective`. The theorem `isDirectSummandOfFiniteFree_of_retract_free` says that an `R`-module `F` (at the ring's universe) with maps `i : F ⟶ free I` and `r : free I ⟶ F`, `i ≫ r = 𝟙 F`, for a finite index type `I`, satisfies `IsDirectSummandOfFiniteFree R F`. A finite index type is equivalent to `ULift (Fin n)`; the associated isomorphism of free module sheaves transports the retraction.

The module docstring also announces Stacks 08FD in this vocabulary (flat modules of finite presentation are locally such summands); that statement is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/FlatFinitelyPresentedSummands.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.exists_coveringSieve_isDirectSummandOfFiniteFree`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
