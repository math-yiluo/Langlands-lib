# Faithfully flat descent of normality

Module `StacksFrontier.RingTheory.IntegrallyClosed.FaithfullyFlatDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

This file shows that a commutative ring is normal if it has a faithfully flat algebra that is normal. Normality is expressed by requiring all prime localizations to be integrally closed domains.

`isDomain_and_isIntegrallyClosed_atPrime_of_faithfullyFlat` (proved as `Stacks.IntegrallyClosed.FlatDescent.solution`) takes a commutative R-algebra S with `Module.FaithfullyFlat R S`. Its hypothesis `hS` requires that each localization of S at a prime be a domain and integrally closed. Its conclusion gives the same two properties for each prime localization of R.

`Stacks.IntegrallyClosed.FlatDescent.algebraMap_dvd_algebraMap_iff` proves that divisibility of two elements holds in R exactly when it holds after mapping into a faithfully flat R-algebra. It uses contraction of the extended principal ideal.

To prove descent, choose a prime of S over each prime of R by faithful flatness. The map on the respective localizations is a flat local homomorphism, hence faithfully flat. An integral fraction of the base localization belongs to the target localization by integral closedness, so its denominator divides its numerator there. Descent of divisibility puts the fraction back in the base localization. The domain property descends because a faithfully flat map is injective.

The theorem writes normality out as a conjunction at each prime, including the domain condition. It applies also when R or S has zero divisors. This is Tag 033G, with normality as in Tag 00GV and the localization step as in Tag 00HR.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [033G](https://stacks.math.columbia.edu/tag/033G) | `isDomain_and_isIntegrallyClosed_atPrime_of_faithfullyFlat` | Normality is inlined as `IsDomain` plus `IsIntegrallyClosed` on `Localization.AtPrime 𝔭` for every prime `𝔭`, as in item (1) of tag 030C and in tag 031S, Mathlib having no predicate for a normal ring; the ring map `R → S` is an `Algebra R S` instance and its faithful flatness is `Module.FaithfullyFlat R S`. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 2.1.13 | `isDomain_and_isIntegrallyClosed_of_faithfullyFlat` | more general |
| EGA | IV 2.1.13 | `solution` | special case |
| EGA | IV 6.5.4 | `isDomain_and_isIntegrallyClosed_atPrime_of_faithfullyFlat` | (i), affine case |
| EGA | IV 2.1.13 | `isDomain_and_isIntegrallyClosed_atPrime_of_faithfullyFlat` | special case |
| EGA | IV 7.5.3 | `isDomain_and_isIntegrallyClosed_atPrime_of_faithfullyFlat` | (vi) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/IntegrallyClosed/FaithfullyFlatDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
