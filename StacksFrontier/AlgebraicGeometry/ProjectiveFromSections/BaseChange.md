# Naturality and base change of the map from generating sections

Module `StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Take an invertible module L on X and `n + 1` global sections generating it on stalks. Given `h : Y → X` and a proof that the pulled-back sections generate `h^*L`, `comp_toProjectiveSpaceAtUniverse` identifies the map constructed from those sections with h followed by the original map to `ℙⁿ_ℤ`. The two morphisms classify the same generating tuple up to isomorphism, by naturality and injectivity of the classification by tuples.

For a commuting square with `g : Y → X` over `u : S′ → S`, `comp_toProjectiveSpaceOver` gives the analogous commutative square with `ℙⁿ_S′ ⟶ ℙⁿ_S` on the target side. The base and integral-model projections determine the two composites. If the original square over u is Cartesian, `isPullback_toProjectiveSpaceOver` proves that the square of maps to projective space is Cartesian by cancellation against the projective-space base-change square. Then `isImmersion_toProjectiveSpaceOver_of_isPullback` transfers an immersion of the original map to the new one. The generation proof for the pulled-back tuple is an explicit input to all four statements.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveFromSections/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
