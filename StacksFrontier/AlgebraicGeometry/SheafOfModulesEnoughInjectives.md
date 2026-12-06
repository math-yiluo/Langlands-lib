# Enough injectives for module sheaves on a scheme

Module `StacksFrontier.AlgebraicGeometry.SheafOfModulesEnoughInjectives`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme `X`, the category of sheaves of modules over `X.ringCatSheaf` has enough injectives (`enoughInjectives_sheafOfModules_ringCatSheaf`), because it is a Grothendieck abelian category. `enoughInjectives_sheafOfModules_structureSheafRing` states the same for modules over `structureSheafRing X.toRingedSpace`, which is the same sheaf of rings by `rfl`. Both are instances.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SheafOfModulesEnoughInjectives.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
