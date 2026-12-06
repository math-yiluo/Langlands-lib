# The principal ideal of a zero scheme in a local frame

Module `StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.LocalEquation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module sheaf L on X, `s ∈ Γ(X, L)`, and an affine open `U ⊆ X`, let `e : Γ(U, L) ≃ Γ(U, 𝒪_X)` be a linear equivalence over `Γ(U, 𝒪_X)`, and put `a = e(s|_U)`. `Stacks.Divisors.zeroScheme_ideal_of_trivialization` gives `ℐ_(Z(s))(U) = (a)`. The defining ideal is spanned by values `φ(s|_U)` for linear functionals `φ`; each equals `aφ(e⁻¹(1))`, and a itself is the value of e. No regularity hypothesis on s is needed for this ideal equality.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/ZeroSchemePullback/LocalEquation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
