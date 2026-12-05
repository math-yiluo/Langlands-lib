# Orbital integrals of product functions on finite products of groups

Module `Langlands.TraceFormula.PiOrbitalProductFormula`, namespace `Langlands.TraceFormula`.

## Contents

For a group `G` and `δ ∈ G`, `orbitalIntegral δ ν f` is the orbital integral
`∫_{G_δ \ G} f(x⁻¹ δ x) dν(x)` (the untwisted case of `twistedOrbitalIntegral`, module
`Langlands.TraceFormula.TwistedOrbital`), and for a character `ω : G →* Circle` trivial on the
centralizer, `weightedOrbitalIntegral ω δ hω ν f` is `∫_{G_δ \ G} ω(x) f(x⁻¹ δ x) dν(x)` (module
`Langlands.TraceFormula.AbstractSimpleWeightedStatement`).

- `orbitalIntegralLinear δ ν h` and `weightedOrbitalIntegralLinear δ ω hω ν h` are these
  integrals as `ℂ`-linear functionals on Schwartz–Bruhat functions on `G`, given that the
  (weighted) orbit functions of all Schwartz–Bruhat functions are `ν`-integrable (hypothesis
  `h`); `orbitalIntegralLinear_apply` and `weightedOrbitalIntegralLinear_apply` unfold them.
- `mem_twistedCentralizer_pi`: for `γ = (γ_i)` in a product `∏_i G_i`, the centralizer of `γ`
  consists of the families `x` with `x_i` in the centralizer of `γ_i` for all `i`.
- `piCentralizerQuotientHomeomorph γ`: the homeomorphism from the coset space of the centralizer
  of `γ` to the product of the coset spaces of the centralizers of the `γ_i`,
  `[x] ↦ ([x_i])_i` (the instance of `piLeftQuotientHomeomorph` from
  `Langlands.TraceFormula.PiQuotientMeasure`).
- `twistedOrbitFunction_pi`, `weightedOrbitFunction_pi`: for finite `ι`, the orbit function of
  `x ↦ ∏_i f_i(x_i)` is the product of the block orbit functions composed with
  `piCentralizerQuotientHomeomorph γ`; with a weight `ω` satisfying `ω(x) = ∏_i ω_i(x_i)`, the
  same holds for the weighted orbit functions.
- `integral_comp_piCentralizerQuotientHomeomorph`, `integrable_comp_piCentralizerQuotientHomeomorph`:
  if `piCentralizerQuotientHomeomorph γ` is measure preserving from `ν` to `Measure.pi ν'`
  (with σ-finite `ν'_i`), then integrals of `q ↦ ∏_i Φ_i(q_i)` against `ν` are products of the
  integrals against the `ν'_i`, and such products of integrable functions are integrable.
- `orbitalIntegral_piTensor`, `weightedOrbitalIntegral_piTensor`: under the same hypothesis, the
  (weighted) orbital integral at `γ` of a pure tensor `piTensor f` is the product of the block
  (weighted) orbital integrals of the `f_i` at the `γ_i`.
- `integrable_twistedOrbitFunction_pi`, `integrable_weightedOrbitFunction_pi`: under the same
  hypothesis, for Hausdorff `G_i`, if the block (weighted) orbit functions of all
  Schwartz–Bruhat functions are integrable, then so are the (weighted) orbit functions of all
  Schwartz–Bruhat functions on `∏_i G_i`.

## Proofs

The linear maps are linear because the (weighted) orbit function of `f + g` and of `a • f` is
the sum and the scalar multiple of orbit functions, checked on coset representatives, together
with Mathlib's `integral_add` and `integral_const_mul`.

The orbit-function identities hold on coset representatives by definition, using
`(x⁻¹ γ x)_i = x_i⁻¹ γ_i x_i` and, for the weights, `Finset.prod_mul_distrib`. The integral and
integrability statements transport along the measure-preserving homeomorphism
(`MeasurePreserving.integral_comp`, `MeasurePreserving.integrable_comp_of_integrable`) and use
Mathlib's finite Fubini theorems `integral_fintype_prod_eq_prod` and
`Integrable.fintype_prod_dep`; the coset spaces of the block centralizers are second countable
since the quotient maps are open (`leftQuotient_isOpenQuotientMap`).

For integrability of all orbit functions, the pure tensors span the Schwartz–Bruhat functions
on the product (`span_piTensor`, module `Langlands.HarmonicAnalysis.SchwartzBruhatPiTensor`),
and the proof is an induction over this span: pure tensors are covered by the product formula,
and the orbit functions of `0`, of sums and of scalar multiples are `0`, sums and scalar
multiples of orbit functions.

## Relation to other results

The ordinary formula `orbitalIntegral_piTensor` is the identity-twist case of the finite product
argument for twisted orbital integrals in `Langlands.TraceFormula.PiTwistedOrbitalIntegralProof`
(theorem `piTwistedOrbitalIntegral`, whose test integrand is unweighted), here for any quotient
measure carried to `Measure.pi ν'`. The weighted formula `weightedOrbitalIntegral_piTensor`, for
a character `ω(x) = ∏_i ω_i(x_i)` and identity twist, is a separate statement, proved in this
module by the same finite Fubini argument. Getz–Hahn, *An Introduction to Automorphic
Representations* (2024), Lemma 17.8.3 and (17.53), (17.55), (17.56), printed pp. 463–465, prove
a related product formula for weighted relative orbital integrals on restricted adelic
products, with normalized restricted product measures. Quotient measures carried to
`Measure.pi ν'` are produced from compatible block data by `exists_compatible_piLeftQuotient`
in `Langlands.TraceFormula.PiQuotientMeasure`.
