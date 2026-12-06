# Lying over for injective integral homomorphisms

Module `StacksFrontier.RingTheory.Spectrum.Prime.Integral`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`integral_overring_surjective` (Stacks 00GQ): for an injective integral ring map `f : R →+* S` of commutative rings, `PrimeSpectrum.comap f : Spec S → Spec R` is surjective, that is, every prime of `R` is the contraction of a prime of `S`. It is Mathlib's lying-over theorem `RingHom.IsIntegral.comap_surjective` applied to the given injection. The statement requires neither a finite map nor an extension of domains.

Two further tags are Mathlib results: Stacks 00GU, going up, is `Ideal.exists_ideal_gt_liesOver_of_lt`, for any algebra with the going-up property, which an integral algebra has; Stacks 05DR, finiteness of the fibres of a finite ring map, is `Algebra.QuasiFinite.finite_comap_preimage_singleton`, for quasi-finite algebras. The module docstring also announces incomparability (Stacks 00GT); that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00GQ](https://stacks.math.columbia.edu/tag/00GQ) | `integral_overring_surjective` |  |
| [00GU](https://stacks.math.columbia.edu/tag/00GU) | `Ideal.exists_ideal_gt_liesOver_of_lt` | for any algebra with the going-up property; an integral one has it by `Algebra.HasGoingUp.of_isIntegral` |
| [05DR](https://stacks.math.columbia.edu/tag/05DR) | `Algebra.QuasiFinite.finite_comap_preimage_singleton` | in the generality of a quasi-finite algebra |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 6.15.5 | `integral_overring_surjective` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Spectrum/Prime/Integral.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `eq_of_le_of_comap_eq_of_isIntegral`, `not_le_and_not_le_of_comap_eq_of_ne`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
