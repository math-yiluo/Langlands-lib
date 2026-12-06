# Quasi-coherence of twists and their chart pullbacks

Module `StacksFrontier.AlgebraicGeometry.TwistChartLocality.ChartQcoh`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isQuasicoherent_twistingSheaf`: for a graded ring 𝒜 and n ∈ ℤ, the twisting sheaf 𝒪(n) on Proj 𝒜 is quasi-coherent as an object of `(Proj 𝒜).Modules`; the proof reads off the existing quasi-coherence instance of the twisting sheaf. `isQuasicoherent_pullback_awayι_twistingSheaf`: for f ∈ 𝒜 d with d > 0, the inverse image of 𝒪(n) along the chart morphism `Proj.awayι 𝒜 f` from the spectrum of the degree-zero localization is quasi-coherent, since inverse image along an open immersion preserves quasi-coherence.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistChartLocality/ChartQcoh.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
