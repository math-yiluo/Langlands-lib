# Finite type passes to module quotients

Module `StacksFrontier.AlgebraicGeometry.Modules.FiniteTypeQuotient`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If an epimorphism of modules on a scheme has a finite-type source, `isFiniteType_of_epi` proves finite type of its target. It applies `Stacks.SheafOfModules.isFiniteType_of_epi` after transporting the epimorphism and the hypothesis from `X.Modules` to sheaves of modules over `X.ringCatSheaf`, which are definitionally the same but carry separate category instances.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/FiniteTypeQuotient.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
