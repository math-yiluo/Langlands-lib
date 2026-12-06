# Structure sheaf restriction between standard Proj opens

Module `StacksFrontier.AlgebraicGeometry.ProjGradedModuleQcoh.StructureRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ℕ-graded ring S, let f, g be homogeneous of positive degree with D₊(g) ⊆ D₊(f). `ProjectiveSpectrum.awayToSection_degreeZeroRingMap` proves that the canonical degree-zero map S₍f₎ → S₍g₎, followed by the canonical map to sections on D₊(g), agrees with the map to sections on D₊(f) followed by restriction.

`val_mapId` identifies enlargement of denominators with the map on ordinary localizations. `map_localizedRingMap` compares the two maps out of S_f into a localization inverting both f and g: they agree because both extend the identity on S. Thus the square commutes by evaluation at each point of D₊(g).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjGradedModuleQcoh/StructureRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
