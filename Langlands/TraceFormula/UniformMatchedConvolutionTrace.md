# Uniform trace comparison for a matched pair of archimedean convolutions

Let `L/K` be an extension of number fields in one universe with a `K`-automorphism `σ`
and a length `l`, let `G` be `GL_{r+1}` over `K` and `W` the Weil restriction of
`GL_{r+1}` from `L` to `K`. The family of finite tests `CyclicMatchedFiniteTests`, its
padding, and the normalization `CyclicFiniteHaarNormalization` are those of the module
`UniformMatchedSmoothingAcrossLevels`; unit concordance outside a level, the quotient
data and the twist are those of `UniformMatchedSmoothingTrace`.

## The measures

Three families of measures at the infinite places occur, with different roles.

- `mF a`, on `GL_{r+1}` of the completion of `K` at an infinite place `a`, and `mL w`, on
  `GL_{r+1}` of the completion of `L` at an infinite place `w`, are the measures for
  which the local convolutions are formed: the matched datum
  `A : MatchedAdelicArchimedeanConvolution K L (r + 1) σ l mF mL` contains at every `a` a
  lower triple `A.lower a` and at every `w` an upper triple `A.upper w` of smooth
  compactly supported functions, the third of which (`value`) is the convolution of the
  first two (`leftTest`, `rightTest`) for `mF a`, respectively `mL w`.
- `A.mWeil a` is a Haar measure on `GL_{r+1}` of the local base change algebra
  `K_a ⊗_K L`. It is a field of `A`, separate from `mL`, and it is the upper measure of
  the local orbital matching: `A.matching a` is the concordance (`AreConcordant`), for
  `mF a` and `A.mWeil a`, of the lower value `(A.lower a).value` with the product of the
  upper values over the infinite places of `L` above `a`.
- `H : CyclicLocalHaarData K L (r + 1)` gives Haar measures `H.base v` and `H.upper v`
  at every place `v` of `K`, on `GL_{r+1}` of the completion and of the local base change
  algebra. They are the measures of the local concordance conditions at all places.

Both statements assume that `H` agrees with the matching measures of `A` at infinity,
`H.base a = mF a` and `H.upper a = A.mWeil a` for every infinite place `a` of `K`, and
that `mL w` is a Haar measure for every infinite place `w` of `L`. The first assumption
makes every `mF a` a Haar measure, since `H.base a` is one. The second is a separate
premise: the structure `A` does not constrain `mL` beyond the convolution identities.

## Statement at a fixed level

`UniformMatchedConvolutionTraceStatement K L r s σ l A H`, for a finite set `s` of
finite places of `K`, is an implication from the following premises.

- The two geometric propositions `GeneralLinearBaseChangeGlobalMatchingStatement`
  (global matching) and `GeneralLinearBaseChangeBasePlaceTraceComparisonStatement` (the
  comparison of the ordinary simple trace formula for `G` with the twisted simple trace
  formula for `W`, with elliptic conditions at a common base place).
- `IsCyclicAlgebra σ l`.
- `UnitConcordanceOutsideLevel K L r s σ l`: the integral indicators are concordant at
  the finite places outside `s`, for every pair of Haar measures giving the integral
  subgroups mass one.
- The agreement of `H` with `mF` and `A.mWeil` at infinity, and the Haar property of
  every `mL w`, as above.
- The quotient data: `ParabolicDynamicStatement`; `G` and `W` connected reductive; a
  commutative group scheme `T` over `K` isomorphic to a split torus on a finite index
  set, with central homomorphisms `iG : T → G` and `iW : T → W` along each of which
  restriction of rational characters is injective with image of finite index; right
  invariance of Haar measure on the two norm-one subgroups;
  `iW = iG ≫ AffineWeil.unit K L G`; and `iW ≫ unitGaloisAut K L G σ = iW`.
- The quotient twist: `Θ` is the automorphism of `W(𝔸_K)` induced by
  `unitGaloisAut K L G σ`, `Γ = positiveRationalSubgroup K W T iW`, and
  `μQ = positiveRationalQuotientHaarMeasure K W T iW`. It is assumed that `Θ` preserves
  `Γ` and that the inverse of the induced automorphism of the quotient `Γ \ W(𝔸_K)`
  preserves `μQ`. Then `J = twistOperator Γ Θ hΘ μQ hΘμ` is the operator `ψ ↦ ψ ∘ Θ⁻¹`
  on `L²` of the quotient.

The conclusion: there is a real `c > 0` such that for every
`P : CyclicMatchedFiniteTests K L r σ l H s` the following holds. Let `f` be the adelic
tensor on `G(𝔸_K)` of the archimedean values `(A.lower a).value`, the functions
`P.lower` and integral indicators outside `s`. Let `φ` be the adelic tensor on
`W(𝔸_K)`, through `cyclicWeilAdelicHomeomorph`, of the archimedean values
`(A.upper w).value`, the functions `P.upper` and integral indicators elsewhere. Both are
integrable for Haar measure. Their integrated operators `R_G(f)` and `R_W(φ)` on the
`L²` spaces of the two quotients (`haarQuotientL2IntegratedAction`) are trace class,
have ranges in the full cuspidal subspaces `fullAEL2CuspidalSubmodule` for `G` and `W`,
and satisfy

`tr(R_W(φ) ∘ J) = c · tr(R_G(f))`.

The theorem `uniformMatchedConvolutionTrace` proves this statement.

## Statement across levels

`UniformMatchedConvolutionAcrossLevelsStatement K L r s₀ σ l A H`, for a starting level
`s₀`, has the premises of the fixed-level statement at `s₀` and one more:

- `CyclicFiniteHaarNormalization K L r H`: at every finite place `v` of `K`, including
  the places of `s₀`, the measure `H.base v` gives the integral subgroup of
  `GL_{r+1}(K_v)` mass one and `H.upper v` gives the integral subgroup of
  `GL_{r+1}(K_v ⊗_K L)` mass one. This is a condition on the chosen measures `H`,
  separate from the unit concordance premise, which concerns the indicators.

The conclusion: there is a real `c > 0` such that the conclusion of the fixed-level
statement holds with this `c` for every level `s ⊇ s₀` and every
`P : CyclicMatchedFiniteTests K L r σ l H s`. The scalar is chosen before the level and
the tests; the archimedean data are those of the fixed `A` throughout. The theorem
`uniformMatchedConvolutionAcrossLevels` proves this statement.

## Proof at a fixed level

The base-place comparison is applied through `uniformBasePlaceConcordantConvolutionTrace`
with the measures of `H`; it gives the scalar `c` and requires, for each family of
tests, a presentation of both adelic tests as convolutions together with local
factorization, local concordance and support conditions.

The Haar property of `mL` and of `mF` makes the products `νE` of the `mL w` and `νF` of
the `mF a` Haar measures on the infinite adelic matrix groups of `L` and `K`
(`isHaarMeasure_infiniteAdelicProductHaar`). By `archimedeanConvolutionTensor`, the
tensor of the local values is the convolution, for the product measure, of the tensors
of the left and of the right local factors. `exists_globalizationTensorConvolution`
then writes each adelic test as a convolution `f₁ * f₂`, respectively `φ₁ * φ₂`, for the
adelic Haar measure, in which the right factor is the tensor of the right archimedean
factors with the given finite tests. This is the only use of the measures `mL`; the
measures `A.mWeil` do not enter the convolutions.

The Hilbert–Schmidt estimates `weilGeneralLinearTensorHilbertSchmidt` and
`generalLinearTensorCuspidalHilbertSchmidt_of_pos` apply to all four factors. The
vanishing constant terms of the finite tests at the two auxiliary places give, for every
proper rational parabolic subgroup, vanishing of the integrals of the two-sided
translates of the right factors against `properParabolicHaarMeasure`
(`globalizationTensorRadicalVanishing`, `weilGlobalizationTensorRadicalVanishing`). The adelic tests factor over the places with
the local factors of the tensors, and `adelicFactorizationLocalControl` transfers the
two ellipticity conditions at the designated base place to the supports of the adelic
tests. Local concordance holds at every place of the level: at a finite place it is the
matching condition of `P` for the measures `H.base`, `H.upper`; at an infinite place `a`
it is `A.matching a`, which is stated for `mF a` and `A.mWeil a` and is rewritten with
the two equalities with `H`. Outside the level, unit concordance is the hypothesis.

## Proof across levels

For each level `s ⊇ s₀` the fixed-level theorem gives a positive scalar valid for all
tests at `s`; unit concordance outside `s` follows from that outside `s₀`. Given two
tests at levels `s` and `s'`, pad both to `s ∪ s'` with `CyclicMatchedFiniteTests.pad`.
Padding requires unit concordance outside the level and
`CyclicFiniteHaarNormalization`: at a new place the padded factors are integral
indicators, which are concordant for every pair of Haar measures of mass one on the
integral subgroups, and the normalization says that `H.base v` and `H.upper v` are such
a pair. By `globalizationTest_padFiniteTensor` padding does not change the adelic
tensors, so the scalar of the level `s ∪ s'` satisfies the trace identity for both
tests. `exists_common_pos_trace_scalar` then gives one scalar for the whole family.

This file does not prove the two geometric premises; they enter as hypotheses of both
statements.
