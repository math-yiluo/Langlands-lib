# Matched convolution traces on the scalar quotients

Let `L/K` be a finite extension of number fields in one universe, `r ≥ 0` (so the rank
`r + 1` is positive), `G` the group `GL_{r+1}` over `K` and `W` the Weil restriction of
`GL_{r+1}` from `L` to `K`. The central torus is the multiplicative group `Z = 𝔾_m` over
`K`, embedded in `G` as the scalar matrices (`GeneralLinear.scalarTorus`) and in `W` as
the diagonal scalars of the base field (`weilGeneralLinearScalarMap`). The quotients are those of
the adelic points by the rational points and the positive part of this scalar torus.

## Statement

`CyclicScalarMatchedConvolutionTraceStatement K L r s₀ σ l A` takes a finite set `s₀` of
finite places of `K`, a `K`-automorphism `σ` of `L`, a natural number `l`, measures `mF`
on `GL_{r+1}` of the infinite completions of `K` and `mL` on `GL_{r+1}` of the infinite
completions of `L`, and a matched pair of archimedean convolutions
`A : MatchedAdelicArchimedeanConvolution K L (r + 1) σ l mF mL`. The measures `mF` and
`mL` are those for which the local convolutions of `A` are formed. The structure `A`
carries a separate family `A.mWeil` of Haar measures on `GL_{r+1}` of the local base
change algebras `K_a ⊗_K L` at the infinite places `a` of `K`, which are the upper
measures of its local orbital matching. The premises are:

- the two geometric propositions `GeneralLinearBaseChangeGlobalMatchingStatement` and
  `GeneralLinearBaseChangeBasePlaceTraceComparisonStatement`;
- `IsCyclicAlgebra σ l`: the extension `L/K` is cyclic of degree `l` with generator `σ`;
- every `mF a` is a Haar measure and every `mL w` is a Haar measure. The structure `A`
  does not by itself make these measures Haar, so both are separate premises.

The conclusion provides

- a finite level `s ⊇ s₀`;
- local Haar data `H : CyclicLocalHaarData K L (r + 1)` which at every finite place `p`
  of `K` are the normalized measures `finiteIntegralHaar K (r + 1) p` on `GL_{r+1}(K_p)`
  and `finiteWeilProductHaar K L (r + 1) p` on `GL_{r+1}(K_p ⊗_K L)`, and which at every
  infinite place `a` are the matching measures of `A`: `H.base a = mF a` and
  `H.upper a = A.mWeil a`;
- the quotient twist. With `Θ` the automorphism of `W(𝔸_K)` induced by
  `unitGaloisAut K L G σ`, `Γ = positiveRationalSubgroup K W Z` and
  `μQ = positiveRationalQuotientHaarMeasure K W Z`, the automorphism `Θ` preserves `Γ`
  and the inverse of the induced automorphism of the quotient preserves `μQ`; `J` is
  the resulting operator `twistOperator` on `L²` of the quotient;
- a real scalar `c > 0` such that for every level `t ⊇ s` and every
  `P : CyclicMatchedFiniteTests K L r σ l H t` the adelic tensors `f` on `G(𝔸_K)`
  (archimedean factors `(A.lower a).value`, finite factors `P.lower`, integral
  indicators outside `t`) and `φ` on `W(𝔸_K)` (archimedean factors `(A.upper w).value`,
  finite factors `P.upper`, integral indicators elsewhere, read through
  `cyclicWeilAdelicHomeomorph`) are integrable for Haar measure, their integrated
  operators `R_G(f)` and `R_W(φ)` on the two scalar quotients are trace class with
  ranges in the full cuspidal subspaces, and `tr(R_W(φ) ∘ J) = c · tr(R_G(f))`.

The level `s`, the data `H`, the twist and `c` are chosen before `t` and `P`. The
structure `CyclicMatchedFiniteTests` (module `UniformMatchedSmoothingAcrossLevels`)
records concordance of the finite factors for `H`, the two auxiliary vanishing
constant-term conditions and the two ellipticity conditions at a common base place. The
theorem `cyclicScalarMatchedConvolutionTrace` proves the statement.

## Proof

The quotient data of the general comparison are verified for the scalar tori.
Connected reductivity of `G` is `isConnectedReductive_generalLinear`; for `W` it is
`cyclicWeilGroup_isConnectedReductive`. The ordinary scalar torus and
`weilGeneralLinearScalarTorus` are the central split components, which gives the
injective, finite-index character restrictions (`weilScalarCharacter_injective`,
`weilScalarCharacter_finiteIndex`). Both norm-one Haar measures are right invariant by
`normOneHaarRightInvariant`, and the parabolic dynamic statement is the theorem
`parabolicDynamic`. The Galois automorphism has finite order and fixes the Weil scalar
embedding, so `positiveQuotientTwistedTraceComparison` gives the preservation of `Γ` and
of the quotient measure needed to define `J`.

The level is enlarged by `unramifiedUnitConcordanceLevel`, which uses the cyclicity
premise and gives unit concordance outside `s`. `cyclicTraceLocalHaar` extends the
infinite measures `mF` and `A.mWeil` by the normalized finite measures; this is where
the Haar property of each `mF a` is used, together with the Haar property of each
`A.mWeil a` recorded in `A`. The normalized finite measures give the integral subgroups
mass one (`finiteIntegralHaar_self`, `finiteWeilProductHaar_self`), which is
`CyclicFiniteHaarNormalization`. With these choices
`uniformMatchedConvolutionAcrossLevels` supplies the scalar and the conclusions at every
larger level; the Haar property of each `mL w` is one of its premises, used there to
realize the upper adelic test as a convolution.

This file does not prove the two geometric premises; they enter as hypotheses of the
statement.
