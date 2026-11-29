# One trace comparison scalar across finite levels

Let `L/K` be an extension of number fields in one universe with a `K`-automorphism `σ`,
let `G` be `GL_{r+1}` over `K` and `W` the Weil restriction of `GL_{r+1}` from `L` to
`K`, and let `s₀` be a finite set of finite places of `K`, the starting level. The
notions of unit concordance outside a level, the quotient data and the twist are those
of the module `UniformMatchedSmoothingTrace`.

## Definitions

`CyclicFiniteHaarNormalization K L r H` says that the local Haar data
`H : CyclicLocalHaarData K L (r + 1)` are normalized at every finite place `v` of `K`,
whether or not `v` lies in a level: `H.base v` gives the integral subgroup of
`GL_{r+1}(K_v)` mass one, and `H.upper v` gives the integral subgroup of
`GL_{r+1}(K_v ⊗_K L)` mass one.

`CyclicMatchedFiniteTests K L r σ l H s` is a family of finite tests at a level `s`. It
consists of

- three designated places: `ellipticPlace` and `lowerCuspidalPlace` in `s`, and
  `upperCuspidalPlace`, a finite place of `L` above `s`;
- Schwartz–Bruhat functions `lower p` on `GL_{r+1}(K_p)` for `p` in `s` and `upper q` on
  `GL_{r+1}(L_q)` for the finite places `q` of `L` above `s`;
- concordance (`AreConcordant`, for the local Galois action of `σ`, the length `l` and
  the measures `H.base p`, `H.upper p`) at every `p` in `s` of `lower p` with the grouped
  upper factor `finiteWeilLocalTensorTest K L (r + 1) s upper p`, the product of the
  `upper q` over the places `q` above `p` read on `GL_{r+1}(K_p ⊗_K L)`;
- vanishing constant terms (`HasVanishingConstantTerms`) of `lower` at
  `lowerCuspidalPlace` and of `upper` at `upperCuspidalPlace`, on the two actual finite
  local groups `GL_{r+1}(K_p)` and `GL_{r+1}(L_q)`;
- two ellipticity conditions at the same base place `ellipticPlace`. On the lower side,
  `IsEllipticSupported`: every point of the support of `lower ellipticPlace` is regular
  elliptic in `GL_{r+1}` of the base completion. On the upper side,
  `IsSigmaEllipticSupported` for the local Galois action of `σ` and length `l`: every
  point of the support of the grouped upper factor at `ellipticPlace` is norm-associated
  to a regular elliptic element of `GL_{r+1}` of that same base completion.

`CyclicMatchedFiniteTests.pad` enlarges a family from `s` to a level `t ⊇ s` by integral
indicators at the new places. It requires `UnitConcordanceOutsideLevel K L r s σ l` and
`CyclicFiniteHaarNormalization K L r H`.

## Statement

`UniformMatchedSmoothingAcrossLevelsStatement K L r s₀ σ m A H` takes a matched
archimedean family `A : MatchedAdelicArchimedeanSmoothing K L (r + 1) σ m μF` and local
Haar data `H`. It is an implication from the following premises.

- The two geometric propositions `GeneralLinearBaseChangeGlobalMatchingStatement`
  (global matching) and `GeneralLinearBaseChangeBasePlaceTraceComparisonStatement` (the
  comparison of the ordinary simple trace formula for `G` with the twisted simple trace
  formula for `W`, with elliptic conditions at a common base place).
- `IsCyclicAlgebra σ (m + 1)`.
- `UnitConcordanceOutsideLevel K L r s₀ σ (m + 1)`: the integral indicators are
  concordant at the finite places outside the starting level, for every pair of Haar
  measures giving the integral subgroups mass one.
- `CyclicFiniteHaarNormalization K L r H`: the chosen measures `H` give both integral
  subgroups mass one at every finite place of `K`, including the places of the starting
  level. This is a condition on `H`, separate from the unit concordance premise, which
  concerns the indicators.
- Agreement at infinity with the fixed matching data: for every infinite place `a` of
  `K`, `H.base a = μF a` and `H.upper a = A.μE a`.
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
  on `L²` of the quotient, the pullback along the inverse of that measure-preserving
  quotient automorphism.

The conclusion: there is a real `c > 0` such that for every level `s ⊇ s₀`, every
exponent `k` and every `P : CyclicMatchedFiniteTests K L r σ (m + 1) H s` the following
holds. Let `f` be the adelic tensor on `G(𝔸_K)` of the archimedean factors
`A.lower (k + 1)`, the functions `P.lower` and integral indicators outside `s`. Let `φ`
be the adelic tensor on `W(𝔸_K)`, through `cyclicWeilAdelicHomeomorph`, of
`A.upper (k + 1)`, the functions `P.upper` and integral indicators elsewhere. Both are
integrable for Haar measure. Their integrated operators `R_G(f)` and `R_W(φ)` on the
`L²` spaces of the two quotients (`haarQuotientL2IntegratedAction`) are trace class,
have ranges in the full cuspidal subspaces `fullAEL2CuspidalSubmodule` for `G` and `W`,
and satisfy

`tr(R_W(φ) ∘ J) = c · tr(R_G(f))`.

The scalar `c` is chosen before the level `s`, the exponent `k` and the tests `P`. Only
the successor smoothing factors `A.lower (k + 1)` and `A.upper (k + 1)` occur. The
theorem `uniformMatchedSmoothingAcrossLevels` proves the statement.

## Proof

Padding uses both hypotheses on the finite places. At a place of the new level `t`
outside `s`, the padded lower factor is the integral indicator and, by
`finiteWeilLocalTensorTest_padFiniteTensor_of_notMem`, the grouped padded upper factor
is the product of the upper integral indicators, which is the integral indicator of
`GL_{r+1}(K_v ⊗_K L)`. Unit concordance outside the level makes these two indicators
concordant for every pair of Haar measures of mass one on the integral subgroups, and
`CyclicFiniteHaarNormalization` says that `H.base v` and `H.upper v` are such a pair.
At the places of `s` the padded factors are the original ones, so the cusp and
ellipticity conditions are unchanged.

For each level `s ⊇ s₀`, the fixed-level comparison `uniformMatchedSmoothingTrace`
gives a positive scalar valid for all exponents and all tests at `s`; unit concordance
outside `s` follows from that outside `s₀`. Given two tests at levels `s` and `s'`, pad
both to `s ∪ s'`. By `globalizationTest_padFiniteTensor` padding does not change the
adelic tensors, so the scalar of the level `s ∪ s'` satisfies the trace identity for
both tests. `exists_common_pos_trace_scalar` then gives one scalar for the whole family:
if some ordinary trace is nonzero it determines the scalar, and when every ordinary
trace vanishes the pairwise comparisons show that all twisted traces vanish and the
scalar can be taken to be one.

This file does not prove the two geometric premises; they enter as hypotheses of the
statement.
