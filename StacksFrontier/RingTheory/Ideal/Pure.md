# Pure ideals and their local and localization tests

Module `StacksFrontier.RingTheory.Ideal.Pure`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let I be an ideal of a commutative ring R.

`Ideal.pure_tfae` (proved as `Stacks.IdealTheory.PureIdealTFAE.solution`) states that eleven conditions on I are equivalent: Mathlib's `I.Pure` (`R ⧸ I` flat over R); `I ⊓ J = I * J` for all ideals J, for all finitely generated J, and for all principal J; every `x ∈ I` satisfies `x = x * y` for some `y ∈ I`; a common such y for every finite subset of I; I localizes to `⊥` or `⊤` at every prime; the support of I is the complement of `V(I)`; I is the kernel of `R → (1 + I)⁻¹R`; `R ⧸ I` is R-algebra isomorphic to some localization of R; and to `(1 + I)⁻¹R`, with `1 + I` written as the preimage of 1 in `R ⧸ I`. The core step is that the equational condition makes `R ⧸ I` the localization at `1 + I`; the local condition leads back to it by a maximal-ideal argument, and flatness follows from the intersection condition.

The file also defines `Ideal.IsPure` (flatness of `R ⧸ I`) and `Ideal.IsPure04PT` (the equational condition), and proves `isPure04PT_imp_isPure` by the equational criterion for flatness. For an ideal J, `purifyIdeal J` is the ideal of elements x with `x * f = x` for some `f ∈ J`; it lies in J (`purifyIdeal_le`). If `V(J)` is stable under generalization, J lies in its radical (`purifyIdeal_radical_ge`), and then it satisfies the equational condition (`purifyIdeal_isPure04PT_of_radical_le`); for `J = vanishingIdeal Z` with `V(J) = Z` it has vanishing locus Z (`purifyIdeal_zeroLocus_eq`). Hence `exists_isPure_zeroLocus_eq`: every closed subset of `Spec R` stable under generalization is `V(I)` for a pure ideal I.

The module docstrings also announce uniqueness of the pure ideal with a given vanishing locus and a characterization of finitely generated pure ideals; the file does not contain them.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [04PS](https://stacks.math.columbia.edu/tag/04PS) | `Ideal.pure_tfae` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Ideal/Pure.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 32 declarations of the source file 23 are kept. The 9 left out are not needed by the results for which the extract is made: `Ideal.IsPure04PT.eq_of_zeroLocus_eq`, `Ideal.IsPure04PT.le_of_radical_le`, `Ideal.isPure_iff`, `bijOn_zeroLocus_isPure`, `isPure_imp_isPure04PT`, `isPure_injective_zeroLocus`, `isPure_zeroLocus_stableUnderGeneralization`, `projective_quotient_span_of_sq_eq_self`, `pure_fg_tfae`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
