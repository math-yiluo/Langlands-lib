# A global test with three prescribed lower factors and a nonzero twisted trace

This module constructs the global test function of the σ-twisted globalization proved in
`SigmaTwistedTraceGlobalizationProof`. It contains one proposition definition and its proof:

- `SigmaFourPlaceGlobalTestStatement K L r m : Prop`;
- `exists_sigmaFourPlaceGlobalTest : SigmaFourPlaceGlobalTestStatement K L r m`.

The construction is the positive form of the global argument of `CyclicEllipticDetection`
(`cyclicEllipticDetection_false`): where that module derives a contradiction from a vanishing
spectral side, this one keeps the nonzero twisted trace and records the shape of the test at
three places.

## Setting

`K` and `L` are number fields in one universe with `L` a finite extension of `K`, `r` and `m`
natural numbers, `W = Res_{L/K} GL_{r+1}` the cyclic Weil group (`cyclicWeilGroup K L (r + 1)`)
and `Φ` its adelic comparison with `GL_{r+1}(𝔸_L)`. For `s ∈ Aut(L/K)`, `τs` is the automorphism
`unitGaloisAut K L (cyclicBaseGroup K (r + 1)) s` of `W` and `Θ = adelicAut K τs` the automorphism
of `W(𝔸_K)` it induces. `Γ = positiveRationalSubgroup K W T i` and
`m_Q = positiveRationalQuotientHaarMeasure K W T i` are the positive rational subgroup and the
quotient measure on `Γ \ W(𝔸_K)` attached to central data `T → W`;
`haarQuotientL2IntegratedAction K W T i hi I eT hc Measure.haar f hf` is the operator `R(f)` on
`L²(Γ \ W(𝔸_K), m_Q)`, `twistOperator Γ Θ hΘ m_Q hΘμ` is the twisting operator `I_Θ`, and
`fullAEL2CuspidalSubmodule` is the cuspidal subspace. For a finite place `p` of `K` and upper
factors `F` (functions on `GL_{r+1}(L_w)` for the places `w | p`), `cyclicLowerTestFactor K L
(r + 1) p F` is their grouped lower factor on `W(K_p)`, and `LocalTwistedOrbitalNonvanishingAt`
is nonvanishing of local twisted orbital integrals (module `NormOneTwistedOrbitalReplaceFactor`).
`HasVanishingConstantTerms` says that all constant terms along proper parabolic subgroups vanish.

## Statement

`SigmaFourPlaceGlobalTestStatement K L r m` says: given

- the adelic localization statement `GeneralLinearWeilAdelicLocalizationStatement`, the
  parabolic dynamic statement `ParabolicDynamicStatement`, connected reductivity of `W`, and
  right invariance of Haar measure on the norm-one subgroup of `W(𝔸_K)`;
- central data `T → W` (an injective character restriction of finite index, a splitting
  `eT : T ≅ 𝔾_m^I`, centrality), `s` with `IsCyclicAlgebra s (m + 1)`, and the condition
  `i ≫ τs = i` that the twist fixes the central data;
- pairwise distinct finite places `p₀, p₁, p₂, p₃` of `K`, and a `K_{p₃}`-algebra isomorphism
  `c₃ : K_{p₃} ⊗_K L ≃ K_{p₃}^{m+1}` carrying the Galois action of `s` to the cyclic shift;
- Borel measurable structures on `W(K_{pⱼ})` for `j = 0, 1, 2`, upper factors `Fⱼ` over `pⱼ` and
  open nonempty sets `Uⱼ ⊆ W(K_{pⱼ})` such that the lower factor of `Fⱼ` has nonzero local
  twisted orbital integrals (for the twist by `τs`) at every point of `Uⱼ`;
- a place `w₁ | p₁` with `F₁ w₁` having vanishing constant terms;

there are `hΘ : ∀ x, Θ x ∈ Γ ↔ x ∈ Γ`, `hΘμ` (the inverse of the induced automorphism of
`Γ \ W(𝔸_K)` preserves `m_Q`), and a Haar-integrable function `f` on `W(𝔸_K)` such that

1. `R(f)` is trace class;
2. `R(f)` has range in the cuspidal subspace;
3. `tr (R(f) ∘ I_Θ) ≠ 0`;
4. for each `j = 0, 1, 2` there is a function `fw` on `W(𝔸_K)` invariant under right translation
   by `W(K_{pⱼ})` (inserted by `ofPlace`) with `f(g) = s_j(g_{pⱼ}) · fw(g)`, where `s_j` is the
   lower factor of `Fⱼ` and `g_{pⱼ} = atPlace K W (.inr pⱼ) g`.

The proposition is defined before the module turns on the high-priority measurable structure
`leftQuotientMeasurableSpace` used in the proof, so its `MeasurePreserving` and `twistOperator`
terms carry the quotient's default measurable structure, as in
`WeilTwistedTraceCuspidalExtractionStatement`.

## Proof

1. **The rational point.** `splitWeilEllipticProduct_isOpen_nonempty` gives a nonempty open set
   `U₃ ⊆ W(K_{p₃})` of points whose ordered product of split coordinates (through `c₃`) is
   regular elliptic. `exists_cyclicRationalNormOnePoint_mem_four_finite_places` (module
   `CyclicAdelicFourPlaceTensor`) gives `t ∈ GL_{r+1}(L)` whose rational norm-one point `δr` has
   components in `U₀, U₁, U₂, U₃`. `isSigmaElliptic_of_splitWeil_twistedConj` at `p₃` makes `t`
   σ-elliptic, hence σ-regular. `cyclicWeilAdelicMap_cyclicRationalNormOnePoint` identifies
   `Φ(δr)` with `t`; `generalLinearWeilTwistedClosedOrbit` and
   `twistedCentralizer_commutative_of_isSigmaElliptic` give a closed twisted orbit and a
   commutative twisted centralizer.
2. **Factors.** `exists_nonneg_kernel_pos` gives nonnegative archimedean kernels `α`, `α'`,
   positive at `1` and at `Φ(δr)_∞`. `exists_positiveCyclicTestExterior` gives a finite set `S`
   of places of `L` and binary exterior factors `b` equal to `1` at `Φ(δr)`. The family `Fam F₃`
   has the factors `F₀, F₁, F₂` over `p₀, p₁, p₂`, a variable family `F₃` over `p₃`, and `b`
   elsewhere; `archimedeanFiniteTensor_eq_fourPlaceTensor` writes each corresponding tensor as
   the product of the four lower factors and `cyclicTestExterior`.
3. **A compact support bound.** `exists_splitWeilOrbitTest` (with no rational classes to avoid)
   gives a binary cutoff `φc` at `p₃`, equal to `1` at `δr` and supported where the ordered
   product is regular elliptic. The adelic points with archimedean component in
   `supp α · supp α'` and finite component in the support of the finite tensor built from `φc`
   form a compact set `Ωad`; `positiveAverageOrbitSupport` gives a compact set `Ω₁` of the
   norm-one subgroup containing the support of the positive average of any test supported in
   `Ωad`. Let `Ω` be the points of `Ω₁` where `φc` equals `1` at `p₃`.
4. **Isolation at `p₃`.** `exists_isolatingSplitWeilOrbitTest` gives a binary test `φ₃` at `p₃`
   with support inside that of `φc`, equal to `1` at `δr`, such that a rational point twisted
   conjugate into `Ω` at a point where `φ₃` is nonzero is rationally twisted conjugate to `δr`.
   Its upper factors `ψ₃` are binary and equal `1` at the components of `Φ(δr)`
   (`eq_one_of_prod_eq_one_of_binary`), and `cyclicLowerTestFactor_eq_of_prod` identifies their
   lower factor with `φ₃`.
5. **The convolution test.** `exists_cyclicConvolution_twistedOrbital_ne_zero_of_four` applied to
   `Fam ψ₃` gives a compact open subgroup `K'` and the convolution `f = f₁ * f₂` of
   `f₁ = α ⊗ 1_{K'}` and `f₂ = α' ⊗ (finite tensor of Fam ψ₃)`. It is a tensor with archimedean
   factor `cK = cyclicArchimedeanConvolution`. Let `f⁺` be the normalized positive average of
   `f`: the function on the norm-one subgroup `W(𝔸_K)¹` whose value at `x` is the integral of
   `f(a · x)` over the positive central points `a` (`positivePointMap`) against
   `normalizedPositiveHaarMeasure`. The twisted orbital integral of `f⁺` at `δr` is nonzero for
   all compatible measures. The support of `f` lies in `Ωad`
   (`cyclicArchimedeanConvolution_mem_of_ne_zero` and `supp φ₃ ⊆ supp φc`).
6. **The single-orbit twisted trace.** The factor `F₁ w₁` has vanishing constant terms, so
   `cyclicWeil_radicalIntegral_eq_zero_of_tensor` kills the radical integrals of `f₂`;
   `cyclicAdelicTensor_isHilbertSchmidt` gives the Hilbert–Schmidt conditions on `f₁` and `f₂`;
   `nonempty_twistedGeometricMeasures_of_commutative` provides geometric measure data `d₀` on
   the norm-one subgroup at `δr`. The lemma `isolateOrbit_of_averageSupport` from
   `CyclicEllipticDetection` applies steps 3 and 4 at `p₃`. If `f⁺(x⁻¹ q Θ(x)) ≠ 0` for
   a rational norm-one point `q` and some `x`, it gives a witness that the orbit meets
   `Ω` with nonzero `φ₃`. Thus `q` is rationally twisted conjugate to `δr` and comes from
   a σ-elliptic point of `GL_{r+1}(L)`. Then
   `generalLinearRationalEllipticSingleOrbitTwistedTrace` gives `hΘ`, `hΘμ`, integrability of
   `f` on `W(𝔸_K)`, trace class of `R(f)`, finiteness of the volume of the rational centralizer
   quotient whenever `d₀.orbitalValue(f⁺) ≠ 0`, and `tr (R(f) ∘ I_Θ) = d₀.term(f⁺)`.
   `cyclicWeil_integratedAction_mem_cuspidal_of_tensor` gives cuspidal range for the compactly
   supported convolution. `cyclicConvolutionTest_apply` identifies its underlying function
   with the convolution integral in the trace formula, so the range conclusion also holds
   for that integral.
7. **The geometric side is nonzero.** The function `f⁺` is also `normOnePositiveAverage`
   of the compactly supported convolution, by `cyclicConvolutionTest_apply`. Its orbital
   value is therefore nonzero by step 5. The lemma `trace_ne_zero_of_geometricTerm` from
   `CyclicEllipticDetection` combines this with positivity and finiteness of the rational
   covolume to give `tr (R(f) ∘ I_Θ) ≠ 0`.
8. **Factorization at `p₀, p₁, p₂`.** By step 2, `f(g)` is the product of the lower factors of
   `F₀, F₁, F₂` at `g_{p₀}, g_{p₁}, g_{p₂}`, of `φ₃(g_{p₃})` and of `cyclicTestExterior` at
   `Φ(g)`. The proof groups the cutoff and exterior into a common factor. This is invariant
   under right translation at each of `p₀, p₁, p₂` by `atPlace_ofPlace_of_ne`,
   `cyclicTestExterior_mul_finitePlacePointInclusion` and `finitePlacePointInclusion_eq_ofPlace`.
   At each of the three places the product of the two remaining lower factors with this common
   factor gives the invariant complement in the desired factorization.

## Origin

The construction adapts the global step of Henniart–Lemaire, *Changement de base et induction
automorphe pour `GL_n` en caractéristique non nulle*, Mém. SMF 124 (2011), II.6.16 (printed
pp. 131–132). Henniart–Lemaire II.6.16 fixes the tests at `v₀` and `v₁`, chooses `δ` by
approximation, and then chooses and shrinks the auxiliary test at `v₂` to isolate its twisted
orbit; the trace formula then produces a cuspidal representation in the space with central
character `χ`. The construction here takes the tests at `p₀, p₁, p₂` and their open sets of
nonvanishing as inputs, chooses `δr` afterwards, and uses a fourth place `p₃` for isolation; its
trace formula is the one on `L²(Γ \ W(𝔸_K))` without central character. The methods are those of
Arthur–Clozel, *Simple algebras, base change, and the advanced theory of the trace formula*
(1989), Chapter 1: finite approximation, regular elliptic support and the separation of rational
classes by a local component in Lemma 2.5 with conditions (3′)–(4′) and in the proof of
Proposition 2.7 (printed pp. 13–17), and the simple twisted trace formula reducing to a single
nonzero geometric term as in §6.3 (printed pp. 56–57).
