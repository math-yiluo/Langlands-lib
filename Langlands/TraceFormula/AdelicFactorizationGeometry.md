# Geometric conditions for restricted adelic tensors

## Setting

Let `K` be a number field and `G` an affine group scheme over `K`. For a
place `j` of `K` (`Place K`; a finite place `v` is `Sum.inr v`),
`atPlace K G j x ∈ G(K_j)` is the component at `j` of an adelic point
`x ∈ G(𝔸_K)`, and `ofPlace K G j z` is the adelic point with component `z`
at `j` and component one at every other place; at a finite place `v` it is
also written `finitePlacePointInclusion K G v z`.

For a finite set `s` of places, functions `loc_j : G(K_j) → ℂ` and subgroups
`U_j ⊆ G(K_j)`, `IsAdelicFactorization K s loc U f` says that
`f : G(𝔸_K) → ℂ` is the restricted tensor: for every `x`,

`f(x) = ∏_{j ∈ s} loc_j(x_j)` if `x_j ∈ U_j` for all `j ∉ s`, and
`f(x) = 0` otherwise.

For a commutative group scheme `T` over `K` with a homomorphism `i : T → G`,
`intrinsicSubgroup K T` is the group of positive points of `T(𝔸_K)`,
`positivePointMap K G T i` its map to `G(𝔸_K)`, `normOneSubgroup K G` the
adelic norm-one subgroup `H`, and, for a measure `ρ` on the positive points,

`normOnePositiveAverage K G T i ρ f x = ∫ f(positivePointMap(a) · x) dρ(a)`

for `x ∈ H`. When `T` is isomorphic to a split torus, `i` is central, the
restriction of characters along `i` is injective and its image has finite
index, `normOneFinitePlaceInclusion K G v T i hi I e hc : G(K_v) → H` is the
finite insertion followed by the removal of its positive-torus factor.

In the second part `G = GL_n` over `K` (`cyclicBaseGroup K n`), `L/K` is a
finite extension of number fields in the same universe,
`W = Res_{L/K} GL_n` (`cyclicWeilGroup K L n`),
`Φ = cyclicWeilAdelicMap K L n : W(𝔸_K) → GL_n(𝔸_L)`, and for a finite
place `v` of `K`, `K_v` is the completion and `E_v = K_v ⊗_K L`
(`LocalBaseChangeAlgebra K L (Sum.inr v)`). For a `K_v`-algebra isomorphism
`c : E_v ≃ K_v^{m+1}`, `splitWeilLocalCoordinates K L n v m c` is the group
isomorphism `κ : W(K_v) ≃ GL_n(K_v)^{m+1}` of the module
`SplitWeilCuspidalFactor`. A function on `GL_n(K_v)` has vanishing constant
terms (`HasVanishingConstantTerms`) when all its two-sided translates are
integrable with integral zero on the unipotent radical of every standard
block parabolic with at least two blocks, for every Haar measure of the
radical. An element of `GL_n` over a field is regular elliptic
(`IsRegularElliptic`) when its characteristic polynomial is separable and
irreducible.

## Statement

`WeilAdelicFactorizationGeometryStatement K n L` asserts the following for

* a `K`-algebra automorphism `σ` of `L` and a natural number `m`;
* finite places `vCusp`, `vEll` of `K` and a finite set `s` of places of `K`
  containing both;
* `K_v`-algebra isomorphisms `cCusp : E_{vCusp} ≃ K_{vCusp}^{m+1}` and
  `cEll : E_{vEll} ≃ K_{vEll}^{m+1}`, the second carrying `id ⊗ σ`
  (`localGalois K L σ (Sum.inr vEll)`) to the forward cyclic shift
  `splitCyclicShift K_{vEll} (m + 1)`;
* subgroups `U_j ⊆ W(K_j)`, two families of local functions `loc₀`, `loc₁`
  and two functions `f₀`, `f₁` on `W(𝔸_K)` with
  `IsAdelicFactorization K s loc₀ U f₀` and
  `IsAdelicFactorization K s loc₁ U f₁`;
* functions `ψ_j : GL_n(K_{vCusp}) → ℂ`, `j ∈ Fin (m + 1)`.

Assume that

1. `f₀` is continuous with compact support;
2. `loc₀` at `vCusp` is the product of the `ψ_j` in the split coordinates:
   `loc₀_{vCusp}(p) = ∏_j ψ_j(κ_{cCusp}(p)_j)` for every `p ∈ W(K_{vCusp})`;
3. some `ψ_j` has vanishing constant terms;
4. for every `p` in the closed support of `loc₁` at `vEll`, the ordered
   product `κ_{cEll}(p)_0 κ_{cEll}(p)_1 ⋯ κ_{cEll}(p)_m ∈ GL_n(K_{vEll})` is
   regular elliptic;
5. `ParabolicDynamicStatement` holds and `W` is connected reductive.

Then

* for every proper rational parabolic subgroup `P` of `W` and all
  `x, y ∈ W(𝔸_K)`, the integral of `z ↦ f₀(x z y)` over the adelic unipotent
  radical of `P`, for the measure `properParabolicHaarMeasure K W hPD hW P`,
  is zero;
* there is a finite place `w` of `L` above `vEll` such that for every `x` in
  the closed support of `f₁`, the component at `w` of `Φ(N(x))` is regular
  elliptic, where `N(x) = x · θ(x) ⋯ θ^m(x)` and `θ^k` is the automorphism
  of `W(𝔸_K)` attached to `unitGaloisAut K L (cyclicBaseGroup K n) σ ^ k`.

No continuity or support hypothesis is placed on `f₁`, and `loc₀`, `loc₁`
are unconstrained away from `vCusp` and `vEll` respectively.

The module also proves the following results.

* `IsAdelicFactorization.exists_exterior`: if `i ∈ s`, there is a function
  `outside` on `G(𝔸_K)` with `f(x) = loc_i(x_i) · outside(x)` for all `x`
  and `outside(x · ofPlace_i(z) · y) = outside(x y)` for all `x`, `y` and
  all `z ∈ G(K_i)`.
* `IsAdelicFactorization.tsupport_atPlace`: if `i ∈ s` and `x` lies in the
  closed support of `f`, then `x_i` lies in the closed support of `loc_i`.
* `IsAdelicFactorization.positiveAverage_local_ne_zero`: for `G` locally of
  finite type, `T` a split torus, a finite place `v ∈ s` and `x ∈ H`, if
  `normOnePositiveAverage K G T i ρ f x ≠ 0` then `loc_v(x_v) ≠ 0`.
* `IsAdelicFactorization.conjugate_atFinitePlace`: for a finite place
  `v ∈ s` and `a ∈ G(K_v)`, with `z = finitePlacePointInclusion K G v a`,
  the function `x ↦ f(z x z⁻¹)` is the restricted tensor of the family
  obtained from `loc` by replacing `loc_v` with `x ↦ loc_v(a x a⁻¹)`, for
  the same `s` and `U`.
* `normOneFinitePlaceInclusion_conj`: the adelic point underlying
  `normOneFinitePlaceInclusion … a` and the insertion
  `finitePlacePointInclusion K G v a` act by the same conjugation on
  `G(𝔸_K)`.
* `normOnePositiveAverage_conj_finitePlace`: the positive average of
  `y ↦ φ(z y z⁻¹)` at `x ∈ H` is the positive average of `φ` at
  `z₁ x z₁⁻¹`, where `z₁ = normOneFinitePlaceInclusion … a`.
* `exists_normOnePositiveAverage_conj_finitePlace_ne_zero_iff`: for
  `r ∈ H`, there is `x ∈ H` with nonzero positive average of
  `y ↦ φ(z y z⁻¹)` at `x⁻¹ r x` if and only if there is `x ∈ H` with
  nonzero positive average of `φ` at `x⁻¹ r x`.
* `ordinaryAdelicFactorization_radicalVanishing`: for `G = GL_n`, a
  continuous compactly supported restricted tensor `f`, a finite place
  `v ∈ s` at which `loc_v`, read on `GL_n(K_v)` through `localGLEquiv`, has
  vanishing constant terms, and under `ParabolicDynamicStatement` and
  connected reductivity of `G`, the integral of `z ↦ f(x z y)` over the
  adelic unipotent radical of every proper rational parabolic is zero.
* `ordinaryAdelicFactorization_ellipticSupport`: for `G = GL_n` and a finite
  place `v ∈ s`, if every point of the closed support of `loc_v` is regular
  elliptic, then every point of the closed support of `f` has a regular
  elliptic component at `v`.
* `weilAdelicFactorization_radicalVanishing` and
  `weilAdelicFactorization_ellipticSupport`: the two conclusions of the
  statement, each for one restricted tensor and one split place.

## Proof

For `exists_exterior`, `outside` is the restricted tensor of the factors at
the places of `s` other than `i`: it is the indicator of the condition
`x_j ∈ U_j` for `j ∉ s` times `∏_{j ∈ s, j ≠ i} loc_j(x_j)`. Inserting a
point at `i` between `x` and `y` changes no component at a place `j ≠ i`,
and `i ∈ s`, so neither the indicator nor the product changes.

`tsupport_atPlace` follows: the preimage of the closed support of `loc_i`
under the continuous map `atPlace` is closed and contains every point where
`f` is nonzero. For `positiveAverage_local_ne_zero`, the component at a
finite place of `positivePointMap(a) · x` is `x_v`
(`atPlace_positivePointMap_mul`), so if `loc_v(x_v) = 0` the integrand of
the average vanishes identically. For `conjugate_atFinitePlace`, conjugation
by `z` conjugates the component at `v` by `a` and fixes all other
components.

The adelic point of `normOneFinitePlaceInclusion … a` is `c⁻¹ z` with `c`
the image of a positive point of the central torus; `c` commutes with every
adelic point (`positivePointMap_commute`), which gives
`normOneFinitePlaceInclusion_conj`. The same commutation moves
`positivePointMap(b)` across `z` inside the integral and gives
`normOnePositiveAverage_conj_finitePlace`. The equivalence
`exists_normOnePositiveAverage_conj_finitePlace_ne_zero_iff` replaces a
witness `x` by `x z₁⁻¹` in one direction and by `x z₁` in the other.

For `ordinaryAdelicFactorization_radicalVanishing`, transport `f` to
`GL_n(𝔸_K)` by `GeneralLinearGroupPoints.adelicHomeomorph`. By
`exists_exterior`, for adelic `a`, `b` the slice
`g ↦ f(a · ι_v(g) · b)` on `GL_n(K_v)`, with `ι_v(g)` the adelic matrix with
component `g` at `v` and one elsewhere, is the constant `outside(a b)` times
the two-sided translate `g ↦ loc_v(a_v g b_v)`, which has vanishing constant
terms. `generalLinearCuspFormLocalVanishing` and
`generalLinearRadicalIntegralVanishing` give the vanishing of the radical
integrals. `ordinaryAdelicFactorization_ellipticSupport` is
`tsupport_atPlace` read through `GlobalizationTensor.finiteComponent_adelicHomeomorph`.

For `weilAdelicFactorization_radicalVanishing`, `Φ` is the underlying map of
a homeomorphic group isomorphism `e : W(𝔸_K) ≃ GL_n(𝔸_L)`
(`generalLinearWeilAdelicTwist`). The function `f₀ ∘ e⁻¹` on `GL_n(𝔸_L)` is
continuous with compact support, and its pullback by `Φ` is `f₀`, which by
`exists_exterior` and hypothesis 2 is the product of the `ψ_j` in the split
coordinates at `vCusp` times `outside`; `outside` is invariant under right
translation by local points at `vCusp`. `splitWeilCuspidalFactor` applies.

For `weilAdelicFactorization_ellipticSupport`, `splitWeilNormProjection`
gives a place `w` of `L` above `vEll` and a ring isomorphism
`K_{vEll} ≃ L_w` under which the component at `w` of `Φ(N(x))` is the image
of the ordered product of the split coordinates of `x_{vEll}`. Regular
ellipticity is preserved by a ring isomorphism
(`generalLinearRingEquiv_isRegularElliptic_iff`), and `x_{vEll}` lies in the
closed support of `loc₁` at `vEll` by `tsupport_atPlace`.

`weilAdelicFactorizationGeometry` proves the statement by combining the last
two theorems.

## Sources

The statement is an internal auxiliary result. The two conclusions are the
hypotheses on the test function in the simple twisted trace formula, a
cuspidal factor at one place and elliptic support at another:
Arthur–Clozel (1989), *Simple algebras, base change, and the advanced
theory of the trace formula*, Ch. 1, §4, and Henniart–Lemaire (2011),
*Changement de base et induction automorphe pour `GL_n` en caractéristique
non nulle*, I.6.7. The description of the Weil restriction at a split place
as a product of copies of `GL_n(K_v)`, with the norm the ordered product of
the coordinates, is Arthur–Clozel (1989), Ch. 1, §5.
