# The summands of an effective Cartier divisor

Module `StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Summands`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let I and J be ideal-sheaf data on a scheme X. The closed subscheme called their sum is defined by the product ideal sheaf. If that subscheme is effective Cartier, `isEffectiveCartierDivisor_left_of_mul` and `isEffectiveCartierDivisor_right_of_mul` prove that both summands are effective Cartier.

On an affine neighbourhood write the product ideal as (f) for a nonzerodivisor f. The lemma `exists_finset_factorization_of_mul_eq_span_singleton` writes f as a finite sum of products aᵢbᵢ, with aᵢ in I and bᵢ in J, and writes each aᵢbᵢ as cᵢf. Cancelling f makes the coefficients cᵢ sum to 1, so at each point some cᵢ is a unit on a basic open around it. The lemma `Ideal.map_eq_span_singleton_of_mul_eq_span_singleton` then gives aᵢ as a generator of the extended first ideal by cancellation of bᵢ: the product aᵢbᵢ is a nonzerodivisor there, so both factors are nonzerodivisors. The affine-local criterion proves the claim for I, and commutativity handles J.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07ZV](https://stacks.math.columbia.edu/tag/07ZV) | `isEffectiveCartierDivisor_left_of_mul` | effectivity of the first summand |
| [07ZV](https://stacks.math.columbia.edu/tag/07ZV) | `isEffectiveCartierDivisor_right_of_mul` | effectivity of the second summand |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartier/Summands.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
