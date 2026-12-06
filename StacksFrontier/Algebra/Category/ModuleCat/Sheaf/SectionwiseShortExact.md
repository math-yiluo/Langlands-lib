# Sectionwise exactness of presheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseShortExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a presheaf of rings R on a category, the evaluation functors at all objects from presheaves of R-modules to modules over the evaluated rings are jointly faithful by `PresheafOfModules.jointlyFaithful_evaluation`: equality of each component gives equality of presheaf morphisms. If `S = (P →[f] Q →[g] T)` is a short complex of presheaves of R-modules with `im f_U = ker g_U` at every object U, `PresheafOfModules.exact_of_sectionwise` gives exactness of S. Joint faithfulness gives joint reflection of isomorphisms in this abelian category, so exactness is detected by the evaluated complexes. The criterion is for exactness at the middle term and does not require injectivity of f or surjectivity of g. The module docstring also announces criteria for short exactness and for sheaves of modules; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SectionwiseShortExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 2 are kept. The 8 left out are not needed by the results for which the extract is made: `PresheafOfModules.shortExact_of_sectionwise`, `SheafOfModules.epi_of_sectionwise_surjective`, `SheafOfModules.exact_of_sectionwise`, `SheafOfModules.mono_of_sectionwise_injective`, `SheafOfModules.sections_apply_apply_eq_zero`, `SheafOfModules.shortExact_of_sectionwise`, `SheafOfModules.shortExact_of_sectionwise'`, `SheafOfModules.shortExact_of_sectionwise_of_epi`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
