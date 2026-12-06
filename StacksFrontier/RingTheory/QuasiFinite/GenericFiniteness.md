# Finiteness near a minimal prime from a finite fibre spectrum

Module `StacksFrontier.RingTheory.QuasiFinite.GenericFiniteness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite type algebra over `R`, assume a minimal prime of `R` has only finitely many primes over it. `Algebra.exists_localization_away_map_finite_of_mem_minimalPrimes_of_finite_primesOver` finds an element outside the prime whose inversion makes the algebra finite over the localized base. The proof first obtains integrality over the localization at the minimal prime, then clears denominators for finitely many algebra generators to spread integrality and hence finiteness to a principal neighborhood.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02ML](https://stacks.math.columbia.edu/tag/02ML) | `Algebra.exists_localization_away_map_finite_of_mem_minimalPrimes_of_finite_primesOver` | The hypothesis is `(𝔭.primesOver S).Finite`; the localizations are arbitrary models (`IsLocalization.Away`), and `R_g → S_g` is the canonical `IsLocalization.Away.map`, whose finiteness is `RingHom.Finite`. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 5.4.6 | `map_le_nilradical` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/QuasiFinite/GenericFiniteness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
