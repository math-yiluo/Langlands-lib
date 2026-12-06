# Surjectivity of the normalized dualizing pullback map

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.BlowUpNormalizedDualizingGeneration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the rational surface singularity situation with nonregular base ring, let ω_A be a dualizing module and let ω_X on the maximal-ideal blowup be a dualizing module normalized relative to ω_A. `epi_normalizedPullbackMap` proves clause (3) of Tag 0B64: the canonical map from the pullback of ω_A to ω_X is an epimorphism.

On the exceptional curve the restriction is the curve's dualizing sheaf twisted by the very ample 𝒪_E(1) of degree at least two. Global generation of ω_X|_E follows from Tag 0B5H, reduced to an algebraic closure of the residue field through Tag 0E32 (`nonempty_generatingSections_pullback_of_isoAlgebraicClosure`). The restriction sequence and vanishing of H¹ for the first twist lift the generating sections upstairs. The canonical map is already surjective on global sections by the normalized trace splitting (`RationalSingularitySituation.surjective_appTop_normalizedPullbackMap`). It is thus surjective on the closed fibre, which is the exceptional divisor (`range_exceptionalImmersion`) and detects surjectivity by properness and finite type of the target module (`epi_of_surjective_appTop_of_generatingSections`). The theorem takes the normalized dualizing module as input and does not construct it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B64](https://stacks.math.columbia.edu/tag/0B64) | `epi_normalizedPullbackMap` | clause (3) in Situation 0B4W with A not regular: for omega_A a dualizing module for A and omega_X the dualizing module of the blowup X of Spec(A) in the maximal ideal, normalized relative to omega_A as in Remark 0B4R (DualizingNormalization: omega_X dualizing with f^!(omega_A) = omega_X in degree zero), the canonical map f^*omega_A -> omega_X of Tag 0BBU (normalizedPullbackMap) is surjective. The source's route: Tag 0B5H at E (via Tag 0E32 to kappa-bar, clause (2) of Tag 0B63 for very ampleness, clause (3) of Tag 0B63 for the degree) gives global generation of omega_X\|_E = omega_E(1) (clause (1)); H^1(X, omega_X(1)) = 0 (clause (2), from that generation) lifts it to Gamma(X, omega_X) = omega_A; surjectivity is detected on the closed fibre. Nothing is carried |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/BlowUpNormalizedDualizingGeneration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.BlowUpDualizing.isZero_firstCohomology_schemeTwist_of_dualizingNormalization`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
