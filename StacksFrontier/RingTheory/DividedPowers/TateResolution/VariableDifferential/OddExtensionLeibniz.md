# Leibniz and divided powers for the odd-variable differential

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.VariableDifferential.OddExtensionLeibniz`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a strictly graded-commutative ℕ-graded `R`-algebra with a graded derivation `dA`, adjoin the square-zero variable `T` of odd degree `d`, and prescribe `D(T) = f ∈ A_{d−1}`, where `D = oddExtensionDifferential`. `oddExtensionDifferential_leibniz` proves the signed product rule `D(xy) = D(x)y + (−1)ⁱ x D(y)` for `x` homogeneous of degree `i` and `y` homogeneous, by comparing the two coefficient components of `A ⊕ AT`. `oddExtensionDifferential_grade_zero` shows that `D` kills degree zero (for `d > 0`) and `oddExtensionDifferential_mem` that it maps degree `n + 1` into degree `n`.

If `dA` is compatible with divided powers `γ` on the positive-even part, `oddExtensionDifferential_compatible` proves `D(γₙ(x)) = D(x)γₙ₋₁(x)` for `n > 0` and `x` in the positive-even part of the extension. Write `x = a + bT` with `a` positive even and `b` odd, use `γₙ(a + bT) = γₙ(a) + γₙ₋₁(a)bT` and `b² = 0`, and apply the base compatibility. Auxiliary public lemmas: `evenPart_comm_oddPart` (even and odd elements commute), `signRingHom_eq_self_evenPart`, and `differential_positiveEvenPart_oddPart` (a graded derivation maps the positive-even part into the odd part).

The module docstring also announces that the extended differential is square-zero when `f` is a cycle; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/VariableDifferential/OddExtensionLeibniz.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 16 are kept. The 5 left out are not needed by the results for which the extract is made: `DividedPowers.TateResolution.differential_mul_even_odd`, `DividedPowers.TateResolution.oddExtensionDifferential_fst`, `DividedPowers.TateResolution.oddExtensionDifferential_snd`, `DividedPowers.TateResolution.oddExtensionDifferential_sq_zero`, `DividedPowers.TateResolution.odd_sign_pow_sub`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
