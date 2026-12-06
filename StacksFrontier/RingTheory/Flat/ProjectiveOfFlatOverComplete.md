# Projectivity from projective reduction and associated primes

Module `StacksFrontier.RingTheory.Flat.ProjectiveOfFlatOverComplete`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Suppose `R` is Noetherian and `I`-adically complete, `S` is a finite type `R`-algebra, and `N` is a finite `S`-module flat over `R`. `Module.projective_of_flat_of_projective_quotient_of_associatedPrimes` proves that `N` is projective over `R` if `N/IN` is projective over `R/I` and `IS + q` is a proper ideal for each prime `q` of `S` associated to the fibre `N ⊗[R] κ(p)`, where `p` is the contraction of `q`.

The condition on associated primes makes `N → N̂` universally injective, and projectivity of `N/IN` makes the completion `N̂` Mittag-Leffler. The Mittag-Leffler property descends to `N` along the universally exact sequence `0 → N → N̂ → N̂/N → 0`; as `N` is also flat and countably generated over `R`, it is projective. The proof works with `ULift N` to put `R` and the module in a common universe.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05DP](https://stacks.math.columbia.edu/tag/05DP) | `Module.projective_of_flat_of_projective_quotient_of_associatedPrimes` | `N/IN` is `N ⧸ I • ⊤`; the contraction `𝔭 = R ∩ 𝔮` is `PrimeSpectrum.comap (algebraMap R S) 𝔮` and `κ(𝔭)` its `ResidueField`; the condition `IS + 𝔮 ≠ S` is the join of ideals being different from `⊤`. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/ProjectiveOfFlatOverComplete.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
