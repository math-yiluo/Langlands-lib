# Localization at the unique prime over a given prime

Module `StacksFrontier.RingTheory.Localization.UniquePrimeOver`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Suppose exactly one prime `q` of an algebra `S` lies over a fixed prime `p` of `R`. If going up holds, or if going down holds and contraction is injective on primes, `localization_eq_of_unique_prime_over` shows that localizing `S` at the image of the complement of `p` also has the localization property for the complement of `q`. Going up is passed as an explicit statement about chains of primes. The key point is that every prime of `S` whose contraction is contained in `p` is contained in `q`; hence an element outside `q` lies in no maximal ideal of the localization and becomes a unit there, and `IsLocalization.of_le` concludes.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00EA](https://stacks.math.columbia.edu/tag/00EA) | `localization_eq_of_unique_prime_over` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Localization/UniquePrimeOver.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
