# Recognizing and gluing divided power structures

Module `StacksFrontier.RingTheory.DividedPowers.Criteria`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Criteria for producing or recognising divided powers on an ideal I of a commutative ring A. Since Mathlib extends divided power operations by zero outside the ideal, a family of operations "is" a divided power structure when it agrees on I with the operations of some `DividedPowers I`.

- `DividedPowers.exists_dividedPowers_iff_factorial_mul_eq_pow`: if A is torsion-free as a ℤ-module, maps γₙ : I → I agree in positive degrees with a divided power structure on I exactly when n! · γₙ(x) = xⁿ for all x ∈ I and n > 0. The converse direction embeds A in ℚ ⊗[ℤ] A and compares with the divided powers x ↦ xⁿ/n! there.
- `DividedPowers.nonempty_dividedPowers_iff_exists_generators_pow_mem_factorial_mul`: under `HasUniqueDiv A`, I carries divided powers exactly when it has a generating set s with xⁿ ∈ (n!)·I for every x ∈ s and n ≥ 1, where (n!)·I is the product of the principal ideal (n!) with I. The condition spreads from s to I by span induction and binomial expansion, and the previous criterion then applies.
- `DividedPowers.exists_dividedPowers_of_axioms_on_generators`: over any commutative ring, given operations satisfying the degree-zero and degree-one normalisations, membership in I in positive degree, the addition rule and the rule γₙ(ax) = aⁿγₙ(x) throughout I, the product rule γₘ(x)γₙ(x) = binom(m+n, m)γₘ₊ₙ(x) and the composition rule γₘ(γₙ(x)) = `uniformBell m n` · γₘₙ(x) (for n ≠ 0) need only be checked on a generating set S of I; the result is a divided power structure agreeing with the operations on I.
- `DividedPowers.existsUnique_on_ideal_add`: divided powers on I and on J that agree on I ⊓ J extend uniquely to I + J, agreeing with both. The glued operation is the convolution γₙ(x + y) = Σ γ_k(x)δ_{n−k}(y), which is independent of the decomposition because the two structures agree on the intersection.

That two divided power structures agree on I · J (Tag 07GQ, part (1)) is Mathlib's `DividedPowers.coincide_on_smul`, and the factorial identity is Mathlib's `DividedPowers.factorial_mul_dpow_eq_pow`. The module docstring also lists uniqueness of divided powers over a torsion-free ring among the results; the file does not contain it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07GM](https://stacks.math.columbia.edu/tag/07GM) | `exists_dividedPowers_iff_factorial_mul_eq_pow` | factorial_criterion |
| [07GM](https://stacks.math.columbia.edu/tag/07GM) | `nonempty_dividedPowers_iff_exists_generators_pow_mem_factorial_mul` | generator_criterion |
| [07GP](https://stacks.math.columbia.edu/tag/07GP) | `exists_dividedPowers_of_axioms_on_generators` |  |
| [07GQ](https://stacks.math.columbia.edu/tag/07GQ) | `existsUnique_on_ideal_add` | part (2) |
| [07GM](https://stacks.math.columbia.edu/tag/07GM) | `DividedPowers.factorial_mul_dpow_eq_pow` | factorial_identity |
| [07GQ](https://stacks.math.columbia.edu/tag/07GQ) | `DividedPowers.coincide_on_smul` | part (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/Criteria.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 19 are kept. The 1 left out are not needed by the results for which the extract is made: `DividedPowers.instSubsingletonDividedPowers`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
