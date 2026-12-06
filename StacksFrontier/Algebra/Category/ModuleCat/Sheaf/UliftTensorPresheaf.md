# Local bijectivity of the module sheafification unit

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UliftTensorPresheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Assume weak sheafification of additive groups and the locally bijective weak-equivalence criterion in the module universe. For a sheaf of rings R and a presheaf of R-modules P on (C,J), `Stacks.SheafOfModules.UliftTensor.sheafifyUnit` gives the map from P to the underlying presheaf of its sheafification, with the same coefficient presheaf. It is the adjunction unit for sheafification along the identity on R. The module and coefficient universes need not agree.

`isLocallyInjective_sheafifyUnit` and `isLocallySurjective_sheafifyUnit` show that this map is locally injective and locally surjective, by the corresponding properties of the sheafification unit of the underlying presheaf of additive groups. The module docstring also describes the universe lift of presheaves of modules, its compatibility with the tensor product and `isoOfLocallyBijective`; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UliftTensorPresheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 3 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.UliftTensor.isLocallyInjective_presheafUliftMap`, `Stacks.SheafOfModules.UliftTensor.isLocallySurjective_presheafUliftMap`, `Stacks.SheafOfModules.UliftTensor.isoOfLocallyBijective`, `Stacks.SheafOfModules.UliftTensor.presheafUlift`, `Stacks.SheafOfModules.UliftTensor.presheafUliftMap`, `Stacks.SheafOfModules.UliftTensor.presheafUliftTensorIso`, `Stacks.SheafOfModules.UliftTensor.tensorPresheafUliftIso`, `Stacks.SheafOfModules.UliftTensor.uliftForPresentation_val`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
