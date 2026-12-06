# The localizing element on a smaller standard open

Module `StacksFrontier.AlgebraicGeometry.ProjGradedModuleQcoh.ChartLocalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `S` be a commutative ℕ-graded ring, `f ∈ S_d` and `a ∈ S_{nd}` with `a f ∈ S_{nd+d}`. In the degree-zero localization of `S` at `f`, `ProjectiveSpectrum.isLocalizationElem_eq_pow` identifies `HomogeneousLocalization.Away.isLocalizationElem` for these degree witnesses with `(a / fⁿ)ᵈ`.

The proof compares the underlying ordinary localization fractions: `(a f)ᵈ / f^{nd+d} = aᵈ / f^{nd}`. This equality needs no positivity assumption on `d`.

The module docstring also announces the localization statements for graded modules at a degree-zero fraction that this identity serves; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjGradedModuleQcoh/ChartLocalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `ProjectiveSpectrum.isLocalizedModule_away_of_pow`, `ProjectiveSpectrum.isLocalizedModule_degreeZeroMap_of_pow`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
