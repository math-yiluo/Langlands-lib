# Cohomology at a terminal object

Module `StacksFrontier.CategoryTheory.Sites.GlobalSections.CohomologyAtTheTerminalObject`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a terminal object U of a site (C, J), `yonedaObjIsoConstPUnit` identifies `yoneda.obj U` with the singleton presheaf. Taking free abelian groups (`freeObjPUnitIsoULiftInt`, `freeYonedaIsoConstULiftInt`) and sheafifying identifies the free abelian sheaf on `yoneda.obj U` with the constant integer sheaf (`freeOfTerminalIsoConstantSheaf`); the integers are universe-lifted.

With abelian sheafification and the requisite Ext groups, for coefficients in `AddCommGrpCat.{v}` with v the universe of the morphisms of C, `h'IsoH` and `h'AddEquivH` identify `Sheaf.H' F n U` with `Sheaf.H F n` for every n, by applying Ext in its first variable to the preceding isomorphism. `subsingleton_H_iff_subsingleton_H'` transfers the vanishing condition, and `subsingleton_H_iff_subsingleton_H'_top` specializes it to the value of the cohomology presheaf at ⊤ on the site of opens of a topological space, ⊤ being terminal (`topIsTerminal`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/GlobalSections/CohomologyAtTheTerminalObject.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 9 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.TerminalCohomology.functorHIso`, `Stacks.Cohomology.TerminalCohomology.functorHIso_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
