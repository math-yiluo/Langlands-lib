# Cohomology vanishing for nonnegative exceptional twists

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.ExceptionalTwistCohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be the blowup of `Spec A` in the maximal ideal, `ℐ` the ideal sheaf of the exceptional curve `i : E → X`, and `𝒪_X(n)`, `𝒪_E(n)` the twists. For `A` a Noetherian local ring, `exists_isZero_secondCohomology_twistSheaf` gives `H²(X, 𝒪_X(n)) = 0` for all large `n`, by the vanishing theorem for twists by a relatively ample module ([Stacks, Tag 02O1]), and `exists_isZero_secondCohomology_exceptionalIdealPow` transfers this to `ℐⁿ` through `ℐⁿ ≅ 𝒪_X(n)`.

In a rational singularity situation, `isZero_firstCohomology_exceptionalIdealPow` gives `H¹(X, ℐⁿ) = 0` for `n ≥ 0` ([Stacks, Tag 0B4Y]). The exceptional curve is a Noetherian space of dimension at most one, so `isZero_secondCohomology_pushforward` gives `H²(X, i_*𝒢) = 0` for every `𝒪_E`-module `𝒢`. The exact sequences `0 → ℐⁿ⁺¹ → ℐⁿ → i_*𝒪_E(n) → 0` therefore carry the eventual vanishing of `H²` down to every `n ≥ 0` (`isZero_secondCohomology_exceptionalIdealPow`). With both vanishings the long exact sequence gives `H¹(X, i_*𝒪_E(n)) = 0`, and since cohomology does not change along a closed immersion, `isZero_firstCohomology_curveTwistSheaf` gives `H¹(E, 𝒪_E(n)) = 0` for `n ≥ 0`, clause (4) of [Stacks, Tag 0B63].

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B63](https://stacks.math.columbia.edu/tag/0B63) | `isZero_firstCohomology_curveTwistSheaf` | clause (4): H^1(E, O_E(n)) = 0 for n >= 0 |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/ExceptionalTwistCohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
