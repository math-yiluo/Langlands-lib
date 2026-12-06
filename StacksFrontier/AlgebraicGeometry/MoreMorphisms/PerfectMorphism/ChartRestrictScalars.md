# Tor amplitude under restriction of scalars

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.ChartRestrictScalars`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let B be an algebra over A and let K be a cochain complex of B-modules. If B in degree zero has Tor amplitude [c,d] over A and K has amplitude [a,b] over B, then K after derived restriction of scalars has amplitude [a+c,b+d] over A. This is Tag 0B66 with the second tensor factor B in degree zero.

`hasTorAmplitudeIn_restrictScalars_of_hasTorAmplitudeIn` works with supplied derived tensor products and the comparison certifying left derivation for tensoring on the right by B-modules. The composition formula is applied to K and B in degree zero; the derived right unitor identifies their tensor with K. `hasTorAmplitudeCanonical_restrictScalars_of_hasTorAmplitudeCanonical` specializes this to canonical amplitude. These are ring-level bounds; the chart statement for a perfect morphism that the module docstring announces is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/ChartRestrictScalars.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.hasFiniteTorDimensionCanonical_restrictScalars_appLE`, `StacksDraft.TorAmplitude.hasFiniteTorDimensionCanonical_restrictScalars`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
