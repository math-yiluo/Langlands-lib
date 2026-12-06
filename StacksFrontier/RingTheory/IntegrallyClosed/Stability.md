# Regular rings, integral closures and products of normal rings

Module `StacksFrontier.RingTheory.IntegrallyClosed.Stability`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

- `main_theorem0567` proves that regular rings are normal. It applies the local criterion in terms of regularity at low-height primes and a depth bound, using the Cohen–Macaulay property of regular local rings. In particular `isIntegrallyClosed_of_isRegularLocalRing` shows that a regular local ring is integrally closed in its fraction field, and `IsRegularRing.isIntegrallyClosed` gives integral closedness for regular domains through their maximal localizations.
- `integralClosure_isNormalDomain` proves that the integral closure of R in a normal domain S is a normal domain. Its fraction field embeds into Frac(S); an element integral over the closure is integral over R by transitivity. Normality of S first puts the element in S and then integrality puts it in the closure.
- `isNormalRing_pi` proves that finite products of normal rings are normal. At a prime of the product, some coordinate idempotent lies outside the prime, so the localization is isomorphic to a localization at a prime of that factor. The factors may have zero divisors globally.

A comment of the file records that Tag 00GZ (a principal ideal domain is integrally closed) is the Mathlib instance chain named in the table below.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0567](https://stacks.math.columbia.edu/tag/0567) | `main_theorem0567` |  |
| [034L](https://stacks.math.columbia.edu/tag/034L) | `integralClosure_isNormalDomain` |  |
| [0CYA](https://stacks.math.columbia.edu/tag/0CYA) | `isNormalRing_pi` |  |
| [00GZ](https://stacks.math.columbia.edu/tag/00GZ) | `PrincipalIdealRing.to_uniqueFactorizationMonoid` | a principal ideal domain is a unique factorization domain |
| [00GZ](https://stacks.math.columbia.edu/tag/00GZ) | `UniqueFactorizationMonoid.instIsIntegrallyClosed` | a unique factorization domain is integrally closed in its field of fractions |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 7.1.6 | `main_theorem0567` | more general |
| EGA | IV 6.13.1 | `main_theorem0567` | special case |
| EGA | IV 7.3.9 | `main_theorem0567` | (i): (iv) implies (vii) |
| EGA | 0 17.1.3 | `isIntegrallyClosed_of_isRegularLocalRing` |  |
| EGA | IV 6.13.1 | `isIntegrallyClosed_of_isRegularLocalRing` | partial |
| EGA | II 6.3.7 | `integralClosure_isNormalDomain` | special case |
| EGA | II 6.3.8 | `integralClosure_isNormalDomain` | special case |
| EGA | II 6.3.9 | `integralClosure_isNormalDomain` | special case |
| EGA | IV 14.5.5 | `integralClosure_isNormalDomain` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/IntegrallyClosed/Stability.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `localization_of_normal_ring_is_normal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 9 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
