# The coefficient formula and uniqueness for an odd variable

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.VariableDifferential.OddExtensionUnique`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring `R`, for a graded algebra `A`, a linear map `dA`, `d : ℕ` and `f ∈ A`, `oddCoefficientDifferential` is the linear operator `(a, b) ↦ (dA a + ε(b) f, dA b)` on pairs, where `ε = signRingHom 𝒜 d` multiplies degree `m` by `(−1)^{dm}`. `oddExtensionDifferential` transports it to the odd-variable extension `A ⊕ AT`; it restricts to `dA` on `A` (`oddExtensionDifferential_inclusion`) and, when `dA` is a graded derivation, sends `T` to `f` (`oddExtensionDifferential_generator`).

For odd `d`, strictly graded-commutative `A` and a graded derivation `dA`, `oddExtensionDifferential_unique` shows that any graded derivation of the extension that agrees with `dA` on `A` and sends `T` to `f` equals `oddExtensionDifferential`: apply the signed Leibniz rule to each homogeneous `bT`, then sum. Further lemmas: `gradingSign_anticommutes_differential` (`ε₁(dA a) + dA(ε₁ a) = 0`), `gradingSign_eq_odd`, `differential_mul_sign` (`dA(ab) = dA(a)b + ε₁(a) dA(b)`), `even_element_commute`, `evenPart_mul_mem`, and `differential_pow_even` (`dA(aⁿ) = n·aⁿ⁻¹ dA(a)` for `a` homogeneous of even degree). No cycle condition on `f` is imposed.

The module docstring describes existence and uniqueness of differentials for both odd and even variables; this file holds only the odd-variable formula, its uniqueness and the sign lemmas.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/VariableDifferential/OddExtensionUnique.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 20 are kept. The 3 left out are not needed by the results for which the extract is made: `DividedPowers.TateResolution.differential_evenPart_oddPart`, `DividedPowers.TateResolution.differential_mul_cycle`, `DividedPowers.TateResolution.gradingSignOdd_anticommutes_differential`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
