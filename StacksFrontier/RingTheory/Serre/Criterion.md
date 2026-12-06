# Serre's criterion for normality

Module `StacksFrontier.RingTheory.Serre.Criterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A Noetherian ring is normal precisely when it is regular in codimension one and satisfies Serre’s depth condition (S₂).

`isDomain_and_isIntegrallyClosed_atPrime_iff_isRegularLocalRing_and_min_two_le_depth` states the equivalence for a commutative Noetherian ring R. On the normal side, every localization Rₚ at a prime p is a domain integrally closed in its fraction field. On the other side, (R₁) requires Rₚ to be regular for primes of height at most one, and (S₂) requires depth Rₚ ≥ min(2, dim Rₚ) at every prime. `Stacks.Serre.NormalityCriterion.solution` proves the equivalence.

Normal local domains of dimension at most one are fields or discrete valuation rings. In higher dimension the four-way alternative for Noetherian local rings gives depth at least two, since integral closedness rules out the finite extension in that alternative. The converse proceeds by induction on prime height. At height at least two, depth and normality on the punctured spectrum give reducedness and exclude the finite extensions that would arise from a nontrivial idempotent or a missing integral element in the total ring of fractions.

The statement expresses normality with both `IsDomain` and `IsIntegrallyClosed` at each prime. The latter measures integral closedness in the total ring of fractions and carries no domain assumption. The depth condition uses `Module.stacksDepth` of Rₚ as a module over itself along its maximal ideal, with the comparison to Krull dimension made in `WithBot ℕ∞`. Noetherianity is required, and the induction uses finiteness of each prime’s height.

## References

Tag 031S is the criterion, with Tag 031P for Serre’s conditions, Tag 00LI for depth, Tag 00PD for discrete valuation rings, and Tag 0BHZ for the local alternative. The file also cites Tag 00GV and Tag 030C for normality and Tag 031R for the reducedness criterion.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [031S](https://stacks.math.columbia.edu/tag/031S) | `isDomain_and_isIntegrallyClosed_atPrime_iff_isRegularLocalRing_and_min_two_le_depth` | Normality is inlined as `IsDomain` plus `IsIntegrallyClosed` on `Localization.AtPrime 𝔭` for every prime `𝔭`, as in item (1) of tag 030C, Mathlib having no predicate for a normal ring; properties `(R_1)` and `(S_2)` are spelled out from Definition 031P at `k = 1` and `k = 2` with `Ideal.height`, `IsRegularLocalRing`, `ringKrullDim` and `Module.depth` (tag 00LI), the depth inequality being read in `WithBot ℕ∞`. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 17.1.4 | `isRegularLocalRing_of_ringKrullDim_eq_zero` | (i) |
| EGA | IV 5.8.6 | `two_le_depth_of_isIntegrallyClosed` | (ii), special case |
| SGA | 2 XI 3.11 | `two_le_depth_of_isIntegrallyClosed` | necessity: (ii) |
| SGA | 2 XI 3.11 | `forward` | necessity: (i) and (ii) |
| EGA | IV 7.3.9 | `backward` | (i) |
| SGA | 2 XI 3.11 | `backward` | sufficiency |
| EGA | IV 5.8.6 | `isDomain_and_isIntegrallyClosed_atPrime_iff_isRegularLocalRing_and_min_two_le_depth` | affine case |
| SGA | 2 XI 3.11 | `isDomain_and_isIntegrallyClosed_atPrime_iff_isRegularLocalRing_and_min_two_le_depth` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Serre/Criterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 8 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
