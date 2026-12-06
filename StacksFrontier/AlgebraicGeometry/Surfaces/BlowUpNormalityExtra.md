# Normal blowup from integrally closed ideal powers

Module `StacksFrontier.AlgebraicGeometry.Surfaces.BlowUpNormalityExtra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine scheme `X` whose ring `R = Γ(X, ⊤)` of global functions is an integrally closed domain, `isNormal_blowUp_ofIdealTop_of_forall_isIntegrallyClosed_pow` proves that the blowup of `X` in an ideal `J ⊆ R` is normal when every power `Jⁿ` is an integrally closed ideal. Normality is checked on the affine charts: for a nonzero `a ∈ J` the chart algebra is an integrally closed domain by the ideal-power criterion, and the chart at `a = 0` is the spectrum of the zero ring.

`isNormal_blowUp_maximalIdeal_of_forall_isIntegrallyClosed_pow` specializes to a local integrally closed domain `A` whose maximal ideal `𝔪` has all powers `𝔪ⁿ` integrally closed: the blowup of `Spec A` in the ideal of `Γ(Spec A, ⊤)` corresponding to `𝔪` under `Γ(Spec A, ⊤) ≅ A` is normal. The isomorphism transports the domain, integral closedness and ideal-power hypotheses.

The module docstring also announces results for principal ideals, discrete valuation rings, and criteria using only the powers `𝔪ⁿ` with `n ≥ 2`; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Surfaces/BlowUpNormalityExtra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isNormal_blowUp_maximalIdeal_of_forall_two_le_isIntegral_affineBlowup`, `AlgebraicGeometry.isNormal_blowUp_maximalIdeal_of_forall_two_le_isIntegrallyClosed_pow`, `AlgebraicGeometry.isNormal_blowUp_maximalIdeal_of_maximalIdeal_eq_span_singleton`, `AlgebraicGeometry.isNormal_blowUp_ofIdealTop_span_singleton`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
