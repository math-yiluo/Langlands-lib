# Immersing relative Proj into projective space over an affine base

Module `StacksFrontier.AlgebraicGeometry.RelativeProjSituation.AffineProjectiveImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over an affine base, the top chart of relative Proj of the finite free graded bundle is an isomorphism. `topBundleIso` identifies `Proj Γ(S, ⊤)[T₀, …, T_d]` with projective space of dimension d over the base through this chart. It respects the projection to the base (`topBundleIso_hom_comp_fst`), and the pullback of the hyperplane sheaf along it is isomorphic to the first twist (`nonempty_pullback_topBundleIso_hom_twistingSheaf`).

For the given graded algebra, assume generation in degree one at the top open, a finite family spanning its degree-one sections, and surjectivity of the degree-zero structure map. The resulting polynomial presentation yields a closed immersion between the absolute top charts. `topImmersion` transports this map through the source top-chart isomorphism and the target model isomorphism. `topImmersion` maps the relative Proj to projective space of dimension `g.card` over the base; `isImmersion_topImmersion` proves that it is an immersion, and `topImmersion_comp_fst` proves that it is over the base. Although the module docstring speaks of a closed immersion, the file states only `IsImmersion` for `topImmersion`.

`nonempty_twistSheaf_iso_pullback_topImmersion` identifies the degree-one relative twist with the pullback of the hyperplane sheaf along that immersion. The statement expresses existence of the twist isomorphism under the given presentation hypotheses.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjSituation/AffineProjectiveImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
