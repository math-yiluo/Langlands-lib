# Base change on a degree-one twist chart

Module `StacksFrontier.AlgebraicGeometry.TwistChartLocality.ChartBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let ψ : 𝒜 →+*ᵍ ℬ be a map of graded algebras and f ∈ 𝒜 1. The degree-zero localization 𝒜(t)₍f₎ of the t-th twist has a one-element basis given by the generator `twistGen`, a fraction of powers of f (`twistDegreeZeroBasis`, from another file).

- `twistDegreeZeroMap_twistGen`: the chart comparison `twistDegreeZeroMap`, m / fᵏ ↦ ψ(m) / ψ(f)ᵏ, carries the generator at f to the generator at ψ(f).
- `bijective_of_basis_unit`: for an algebra P → Q, a Q-linear map Q ⊗_P M → N sending 1 ⊗ b to c, where b and c are one-element bases of M and N, is bijective, since base change carries the basis of M to a basis of Q ⊗_P M.
- `isIso_of_tmul_eq_twistDegreeZeroMap`: any morphism of ℬ₍ψ f₎-modules from the extension of scalars ℬ₍ψ f₎ ⊗ 𝒜(t)₍f₎ to ℬ(t)₍ψ f₎ that sends 1 ⊗ z to `twistDegreeZeroMap z` is an isomorphism, by the two previous lemmas.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistChartLocality/ChartBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
