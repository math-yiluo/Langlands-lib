# Parameters and nonzerodivisors in one-dimensional local rings

Module `StacksFrontier.AlgebraicGeometry.Variety.DeltaInvariant.Parameters`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a Noetherian local ring with `ringKrullDim A = 1`. For f in the maximal ideal, `IsLocalRing.radical_span_eq_maximalIdeal_iff_notMem_minimalPrimes` says that the radical of (f) is the maximal ideal exactly when f lies in no minimal prime, since every prime is minimal or maximal. Such an f exists (`exists_radical_span_eq_maximalIdeal`).

Depth is the library's `Module.stacksDepth A (maximalIdeal A) A`. At depth one the associated primes are exactly the minimal ones, so avoiding the minimal primes is equivalent to being a nonzerodivisor (`notMem_minimalPrimes_iff_mem_nonZeroDivisors_of_depth_eq_one`, for any f). For f in the maximal ideal it is also equivalent to the existence of an A-algebra isomorphism from the localization away from f to the total ring of fractions (`notMem_minimalPrimes_iff_localizationAway_equiv_fractionRing_of_depth_eq_one`): every nonzerodivisor g divides a power of f, as f lies in the radical of (g). A reduced such ring has depth one (`depth_eq_one_of_isReduced`): depth is bounded by dimension, and the maximal ideal contains a regular element.

The module docstring also announces descriptions of the localization away from f as the product of the localizations at the minimal primes, or of the residue fields in the reduced case; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0C3R](https://stacks.math.columbia.edu/tag/0C3R) | `radical_span_eq_maximalIdeal_iff_notMem_minimalPrimes` | parts (1) and (2) |
| [0C3R](https://stacks.math.columbia.edu/tag/0C3R) | `exists_radical_span_eq_maximalIdeal` | existence |
| [0C3R](https://stacks.math.columbia.edu/tag/0C3R) | `notMem_minimalPrimes_iff_mem_nonZeroDivisors_of_depth_eq_one` | part (4) |
| [0C3R](https://stacks.math.columbia.edu/tag/0C3R) | `notMem_minimalPrimes_iff_localizationAway_equiv_fractionRing_of_depth_eq_one` | part (5) |
| [0C3R](https://stacks.math.columbia.edu/tag/0C3R) | `depth_eq_one_of_isReduced` | reduced rings have depth one |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/DeltaInvariant/Parameters.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 10 are kept. The 2 left out are not needed by the results for which the extract is made: `IsLocalRing.notMem_minimalPrimes_iff_localizationAway_equiv_pi_localizationAtPrime`, `IsLocalRing.notMem_minimalPrimes_iff_localizationAway_equiv_pi_residueField_of_isReduced`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
