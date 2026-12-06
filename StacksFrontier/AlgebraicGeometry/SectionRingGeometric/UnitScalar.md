# The monoidal unit as the free rank-one module sheaf

Module `StacksFrontier.AlgebraicGeometry.SectionRingGeometric.UnitScalar`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X, `Stacks.SectionRingGeometric.unitModule` is the free rank-one `𝒪_X`-module sheaf, expressed using `SheafOfModules.unit` for the structure sheaf. `Stacks.SectionRingGeometric.unitComparison` identifies the monoidal unit of `X.Modules` with this module. It is the unit comparison of the sheafified tensor structure: sheafifying an object already a sheaf gives an isomorphic object. The module docstring announces the identification of the endomorphisms of the monoidal unit with the global functions and their action on global sections; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionRingGeometric/UnitScalar.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 2 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
