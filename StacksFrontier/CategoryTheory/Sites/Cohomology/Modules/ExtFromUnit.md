# Ext from the structure sheaf computes cohomology

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.ExtFromUnit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings `R` on a small site and a sheaf of `R`-modules `M`, `extEquivCohomology` identifies Extⁿ(R, M), the Ext group out of the unit module `SheafOfModules.unit R`, additively with Hⁿ(C, M) = `(cohomologyFunctor R n).obj M` for every natural number n. It evaluates the comparison `extCohomologyDeltaIso` of universal δ-functors at M and n via `deltaFunctorEval`, and undoes the universe lift. The module docstring also announces the agreement with the degree-one map and the same equivalence written as a morphism group in the derived category, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Modules/ExtFromUnit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.SiteModules.derivedHomEquivCohomology`, `Stacks.Cohomology.SiteModules.extEquivCohomology_one`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
