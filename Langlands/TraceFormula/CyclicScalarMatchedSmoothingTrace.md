# Matched smoothing on the scalar adelic quotients

Let `L/K` be a finite extension of number fields in one universe, `r ≥ 0` (so the rank
`r + 1` is positive), `G` the group `GL_{r+1}` over `K` and `W` the Weil restriction of
`GL_{r+1}` from `L` to `K`. The central torus is the multiplicative group `Z = 𝔾_m` over
`K`, embedded in `G` as the scalar matrices (`GeneralLinear.scalarTorus`) and in `W` as
the diagonal scalars of the base field (`weilGeneralLinearScalarMap`). The quotients are those of
the adelic points by the rational points and the positive part of this scalar torus.

## Statement

`CyclicScalarMatchedSmoothingTraceStatement K L r s₀ σ m A` takes a finite set `s₀` of
finite places of `K`, a `K`-automorphism `σ` of `L`, a natural number `m`, measures `μF`
on `GL_{r+1}` of the infinite completions of `K`, and a matched archimedean smoothing
`A : MatchedAdelicArchimedeanSmoothing K L (r + 1) σ m μF`. Its premises are:

- the two geometric propositions `GeneralLinearBaseChangeGlobalMatchingStatement` and
  `GeneralLinearBaseChangeBasePlaceTraceComparisonStatement`;
- `IsCyclicAlgebra σ (m + 1)`: the extension `L/K` is cyclic of degree `m + 1` with
  generator `σ`;
- each supplied base archimedean measure `μF a` is a Haar measure. The smoothing
  structure `A` carries Haar measures `A.μE` on the upper local algebras at infinity,
  but does not by itself make the base measures Haar, so this is a separate premise.

The conclusion provides

- a finite level `s ⊇ s₀`;
- local Haar data `H : CyclicLocalHaarData K L (r + 1)` which at every finite place `p`
  of `K` are the normalized measures `finiteIntegralHaar K (r + 1) p` on `GL_{r+1}(K_p)`
  and `finiteWeilProductHaar K L (r + 1) p` on `GL_{r+1}(K_p ⊗_K L)`, and which at every
  infinite place `a` preserve the prescribed measures: `H.base a = μF a` and
  `H.upper a = A.μE a`;
- the quotient twist. With `Θ` the automorphism of `W(𝔸_K)` induced by
  `unitGaloisAut K L G σ`, `Γ = positiveRationalSubgroup K W Z` and
  `μQ = positiveRationalQuotientHaarMeasure K W Z`, the automorphism `Θ` preserves `Γ`
  and the inverse of the induced automorphism of the quotient preserves `μQ`; `J` is
  the resulting operator `twistOperator` on `L²` of the quotient;
- a real scalar `c > 0` such that for every level `t ⊇ s`, every exponent `k` and every
  `P : CyclicMatchedFiniteTests K L r σ (m + 1) H t` the adelic tensors `f` on `G(𝔸_K)`
  (factors `A.lower (k + 1)`, `P.lower`, integral indicators outside `t`) and `φ` on
  `W(𝔸_K)` (factors `A.upper (k + 1)`, `P.upper`, integral indicators elsewhere, read
  through `cyclicWeilAdelicHomeomorph`) are integrable for Haar measure, their
  integrated operators `R_G(f)` and `R_W(φ)` on the two scalar quotients are trace
  class with ranges in the full cuspidal subspaces, and
  `tr(R_W(φ) ∘ J) = c · tr(R_G(f))`.

The level `s`, the data `H`, the twist and `c` are chosen before `t`, `k` and `P`. The
uniform conclusion uses the smoothing factors of `A` at each successor exponent `k + 1`.
The structure `CyclicMatchedFiniteTests` (module `UniformMatchedSmoothingAcrossLevels`)
records concordance of the finite factors for `H`, the two auxiliary vanishing
constant-term conditions and the two ellipticity conditions at a common base place. The
theorem `cyclicScalarMatchedSmoothingTrace` proves the statement.

## Proof

The quotient data of the general comparison are verified for the scalar tori.
Connected reductivity of `G` is `isConnectedReductive_generalLinear`; for `W` it follows
by extension of scalars and `isConnectedReductive_restriction`
(`cyclicWeilGroup_isConnectedReductive`). The ordinary scalar torus and
`weilGeneralLinearScalarTorus` are the central split components, which gives the
injective, finite-index character restrictions (`weilScalarCharacter_injective`,
`weilScalarCharacter_finiteIndex`). Both norm-one Haar measures are right invariant by
`normOneHaarRightInvariant`, and the parabolic dynamic statement is the theorem
`parabolicDynamic`. The Galois automorphism has finite order and fixes the Weil scalar
embedding, so `positiveQuotientTwistedTraceComparison` gives the preservation of `Γ` and
of the quotient measure needed to define `J`.

The level is enlarged by `unramifiedUnitConcordanceLevel`, which uses the cyclicity
premise and gives unit concordance outside `s`. `cyclicTraceLocalHaar` extends the
prescribed infinite measures by the normalized finite measures; this is where the Haar
property of each `μF a` and of each `A.μE a` is used, since `CyclicLocalHaarData`
requires Haar measures at every place. The normalized finite measures give the integral
subgroups mass one (`finiteIntegralHaar_self`, `finiteWeilProductHaar_self`). With
these choices `uniformMatchedSmoothingAcrossLevels` supplies the scalar and the
conclusions at every larger level.

This file does not prove the two geometric premises; they enter as hypotheses of the
statement.
