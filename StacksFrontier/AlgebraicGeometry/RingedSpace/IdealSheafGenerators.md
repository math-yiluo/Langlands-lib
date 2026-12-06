# The structure sheaf as a module on a ringed space

Module `StacksFrontier.AlgebraicGeometry.RingedSpace.IdealSheafGenerators`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`structureSheafModule` views the structure sheaf of a ringed space as a sheaf of modules over itself (`SheafOfModules.unit`). In this form an ideal subsheaf can be regarded as a submodule sheaf. This abbreviation is the only declaration of the file: the module docstring announces stalk ideals, cotangent fibres and the comparison of local generators of an ideal sheaf (Tag 067N), which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RingedSpace/IdealSheafGenerators.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 1 are kept. The 21 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
