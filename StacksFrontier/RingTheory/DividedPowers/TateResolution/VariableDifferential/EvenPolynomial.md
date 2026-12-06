# Coefficient differential on an even divided-power extension

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.VariableDifferential.EvenPolynomial`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring `R`, take a graded `R`-algebra `A` with grading `𝒜`, an `R`-linear map `dA`, and `f : A`. On the divided-power polynomial algebra `EvenVariableAlgebra A`, `evenCoefficientDifferential` sends a coefficient `a` at index `n` to `dA(a) T⁽ⁿ⁾ + (sign(a) f) T⁽ⁿ⁻¹⁾`, the second term absent for `n = 0`, where `sign` multiplies degree `i` by `(−1)ⁱ`. `evenPolynomialDifferential` sums these contributions.

- `evenPolynomialDifferential_monomial` evaluates it on a monomial `a T⁽ⁿ⁾`, and `evenPolynomialDifferential_coeff` gives its coefficient in index `n` as `dA(xₙ) + sign(xₙ₊₁) f`.
- `evenPolynomialDifferential_inclusion` shows that it extends `dA`; `evenPolynomialDifferential_generator` shows that it sends `T` to `f` when `dA` is a graded derivation.
- `evenPolynomialDifferential_isGradedDerivation` assumes `𝒜` strictly graded-commutative, `dA` a graded derivation, `d` positive and even, and `f ∈ 𝒜 (d − 1)`. The extension then kills degree zero, lowers degree by one and satisfies the signed Leibniz rule for the grading in which `T` has degree `d`. The private Leibniz proof reduces to homogeneous monomials and Pascal's identity for the product coefficients. No square-zero or cycle hypothesis is needed.
- `evenPolynomialDifferential_dpow_monomial_one` checks, for a graded derivation `dA`, that the differential of the `n`-th divided power of `T⁽ⁱ⁾` (with `n ≠ 0`, `i > 0`) is the differential of `T⁽ⁱ⁾` times its `(n − 1)`-th divided power.
- `evenPolynomialDifferential_dpow_add` is a lemma about `dA` and a divided-power structure `γ` on `A` itself: if positive even `x` and `y` satisfy `dA(γ.dpow m z) = dA z · γ.dpow (m − 1) z` for all `m ≠ 0`, then so does `x + y`.

The module docstring also says that the differential is square-zero for a cycle `f` and that both one-variable extensions are differential graded algebras; those results are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/VariableDifferential/EvenPolynomial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 15 are kept. The 3 left out are not needed by the results for which the extract is made: `DividedPowers.TateResolution.evenPolynomialDifferential_isDGA`, `DividedPowers.TateResolution.evenPolynomialDifferential_sq_zero`, `DividedPowers.TateResolution.oddExtensionDifferential_isDGA`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
