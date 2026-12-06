# Sections of twists on the exceptional curve

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.ExceptionalTwistSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a rational surface singularity situation with base `A`, `nonempty_curveTwistSheafSections_iso_gradedPiece` identifies the global sections of the `n`-th twist `𝒪_E(n)` on the exceptional curve `E`, as an `A`-module, with `𝔪ⁿ/𝔪·𝔪ⁿ = 𝔪ⁿ/𝔪ⁿ⁺¹`, for every `n ≥ 0`. The comparison uses the short exact sequence `0 ⟶ ℐⁿ⁺¹ ⟶ ℐⁿ ⟶ i_*𝒪_E(n) ⟶ 0` obtained by twisting the exceptional divisor sequence. Its map onto `i_*𝒪_E(n)` is surjective on global sections because `H¹(X, ℐⁿ⁺¹) = 0` (`surjective_moduleGlobalSections_map_exceptionalTwistedSequence_g`), and the sequence is exact in the middle on global sections (`range_eq_ker_moduleGlobalSections_map_exceptionalTwistedSequence`).

The global functions on the blowup identify with `A` (`bijective_globalFunctionsRingHom`). Under this identification the sections of `ℐⁿ` identify with `𝔪ⁿ` (`idealSheafGlobalSections_exceptionalIdealPow_centre`, `exceptionalIdealPowSectionsEquivIdeal`), and the image of the first map of the sequence with `𝔪ⁿ⁺¹` (`mem_range_moduleGlobalSections_map_exceptionalTwistedSequence_f`). Taking the quotient gives the result; no `H²` is used.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B63](https://stacks.math.columbia.edu/tag/0B63) | `nonempty_curveTwistSheafSections_iso_gradedPiece` | clause (5): H^0(E, O_E(n)) = m^n/m^(n+1) for every n >= 0 |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/ExceptionalTwistSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
