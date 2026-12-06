# The punctured spectrum

Module `StacksFrontier.AlgebraicGeometry.LocalCohomology.PuncturedSpectrum`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a local ring A, `Stacks.LocalCohomology.puncturedSpectrumOpens` is the open complement of its unique closed point in the prime spectrum. `Stacks.LocalCohomology.puncturedSpectrum` views this as an open of the scheme Spec A. Openness is the closedness of the singleton closed point. The scheme-level open is stated for a local ring given as an object of `CommRingCat`. The module docstring also announces, for a one-dimensional local domain, the description of the punctured spectrum as a basic open consisting of the generic point and the computation of its sections as a fraction field, and its behaviour under surjective local homomorphisms; these are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LocalCohomology/PuncturedSpectrum.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 2 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.LocalCohomology.basicOpen_eq_singleton_bot`, `Stacks.LocalCohomology.closedPoint_notMem_puncturedSpectrumOpens`, `Stacks.LocalCohomology.isFractionRing_sections_preimage_puncturedSpectrum`, `Stacks.LocalCohomology.isFractionRing_sections_puncturedSpectrum`, `Stacks.LocalCohomology.isLocalization_away_sections_of_eq_basicOpen`, `Stacks.LocalCohomology.mem_puncturedSpectrumOpens_iff`, `Stacks.LocalCohomology.notMem_bot_asIdeal`, `Stacks.LocalCohomology.preimage_puncturedSpectrum`, `Stacks.LocalCohomology.puncturedSpectrumOpens_eq_basicOpen`, `Stacks.LocalCohomology.puncturedSpectrum_eq_basicOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
