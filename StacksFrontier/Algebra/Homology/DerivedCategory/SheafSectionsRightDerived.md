# Additivity of evaluation on sheaves

Module `StacksFrontier.Algebra.Homology.DerivedCategory.SheafSectionsRightDerived`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let J be a Grothendieck topology on C and let A be a preadditive coefficient category with zero morphisms. For X in Cᵒᵖ, `stacks_additive_sheafSections_obj` gives additivity of the functor evaluating a sheaf at X. Addition of sheaf morphisms is computed componentwise, so evaluating a sum is the sum of the evaluations. The module docstring also discusses derived sections; no derived-sections result is asserted here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/SheafSectionsRightDerived.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `SheafOfModules.hasPointwiseRightDerivedFunctor_sectionsComplex_comp_Q`, `SheafOfModules.hasRightDerivedFunctor_sectionsComplex_comp_Q`, `SheafOfModules.isRightDerivedFunctor_sectionsComplex_iff`, `SheafOfModules.sectionsComplexToAddCommGrp`, `SheafOfModules.sectionsToAddCommGrp`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Sheaf.additive_sheafSections_obj` is `CategoryTheory.Sheaf.stacks_additive_sheafSections_obj` here.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
