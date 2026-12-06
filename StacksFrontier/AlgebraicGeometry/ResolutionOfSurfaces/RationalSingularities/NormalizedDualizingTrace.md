# Trace and the canonical pullback map for a normalized dualizing module

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.NormalizedDualizingTrace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a normal modification f in the rational surface singularity situation, suppose f^!ω_A is identified with the module ω_X in degree zero. The counit of derived pushforward and twisted inverse image gives the trace `normalizedTrace` H⁰(X,ω_X) → ω_A (X locally Noetherian). `bijective_normalizedTrace` proves that it is an isomorphism by using the normalization pairing on the structure sheaf. Rationality gives vanishing of H¹(X, 𝒪_X), and the global functions on the normal modification are A; under these identifications the pairing is the trace. `normalizedTraceIso` is the resulting isomorphism H⁰(X,ω_X) ≅ ω_A, for ω_A a dualizing module.

The inverse trace corresponds under the pullback and global-sections adjunction to `normalizedPullbackMap`, the canonical map f^*ω_A → ω_X of Tag 0BBU. The file does not assert surjectivity of that pullback map, which the module docstring announces.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BBU](https://stacks.math.columbia.edu/tag/0BBU) | `bijective_normalizedTrace` | the trace H^0(X, omega_X) -> omega_A of the dualizing module normalized relative to omega_A (Remark 0B4R: f^!(omega_A) = omega_X in degree zero) is an isomorphism; the canonical map f^*omega_A -> omega_X is normalizedPullbackMap |
| [0BBU](https://stacks.math.columbia.edu/tag/0BBU) | `normalizedPullbackMap` | the canonical map f^*omega_A -> omega_X induced by the trace isomorphism, for the dualizing module normalized relative to omega_A |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/NormalizedDualizingTrace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RationalSingularitySituation.DualizingNormalization.bijective_normalizedTrace`, `AlgebraicGeometry.RationalSingularitySituation.epi_normalizedPullbackMap_of_epi_counit`, `AlgebraicGeometry.RationalSingularitySituation.normalizedPullbackMap_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
