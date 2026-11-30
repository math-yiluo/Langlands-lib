# A cuspidal split factor gives adelic radical vanishing

## Setting

Let `L/K` be a finite extension of number fields (in one universe), `n` and
`m` natural numbers, and `v` a finite place of `K`. Write
`W = Res_{L/K} GL_n` (`cyclicWeilGroup K L n`),
`Φ = cyclicWeilAdelicMap K L n : W(𝔸_K) → GL_n(𝔸_L)` for the adelic
comparison map, `K_v` for the completion of `K` at `v` and
`E_v = K_v ⊗_K L` (`LocalBaseChangeAlgebra K L (Sum.inr v)`). For a local
point `g ∈ W(K_v)`, `ofPlace K W (Sum.inr v) g` is the adelic point with
component `g` at `v` and component one at every other place, and
`atPlace K W (Sum.inr v) x` is the component at `v` of an adelic point `x`.

The place `v` is assumed split in the following sense: a `K_v`-algebra
isomorphism

`cSplit : E_v ≃ K_v^{m+1}` (`Fin (m + 1) → K_v`)

is given. `splitWeilLocalCoordinates K L n v m cSplit` is the group
isomorphism

`κ : W(K_v) ≃ GL_n(K_v)^{m+1}`

obtained by composing `localPointsEquiv K L n (Sum.inr v) : W(K_v) ≃ GL_n(E_v)`,
the isomorphism `localSplitGLEquiv` induced by `cSplit` on invertible
matrices, and the coordinates `splitGLCoordinates` of the general linear
group over a finite product of rings.

A function `φ` on `GL_n(R)`, for a topological ring `R`, has vanishing
constant terms (`HasVanishingConstantTerms φ`) when, for every standard
block parabolic with at least two blocks, every Haar measure `μ` on its
unipotent radical `U` and all `x, y ∈ GL_n(R)`, the function
`u ↦ φ(x u y)` is `μ`-integrable on `U` with integral zero.

## Statement

`SplitWeilCuspidalFactorStatement K L n v m cSplit` asserts the following.
Assume `ParabolicDynamicStatement` and that `W` is connected reductive. Let

* `f : GL_n(𝔸_L) → ℂ` be continuous with compact support,
* `ψ_j : GL_n(K_v) → ℂ` be functions for `j ∈ Fin (m + 1)`, and
* `exterior : W(𝔸_K) → ℂ` be a function,

such that

1. for some index `i`, `ψ_i` has vanishing constant terms;
2. for every `x ∈ W(𝔸_K)`,
   `f(Φ(x)) = (∏_j ψ_j(κ(x_v)_j)) · exterior(x)`, where `x_v` is the
   component of `x` at `v`;
3. for every `x ∈ W(𝔸_K)` and every `g ∈ W(K_v)`,
   `exterior(x · ofPlace g) = exterior(x)`.

Then for every proper rational parabolic subgroup `Q` of `W` and all
`x, y ∈ W(𝔸_K)`, the integral of `z ↦ f(Φ(x z y))` over the adelic
unipotent radical of `Q`, for the measure
`properParabolicHaarMeasure K W hPD hW Q`, is zero.

No hypothesis is placed on the functions `ψ_j` with `j ≠ i` or on
`exterior` beyond 2 and 3.

The module also proves three intermediate results.

* `splitWeilLocalInsertion`: for every index `i` there are a finite place
  `q` of `L` above `v` and a ring isomorphism `e : L_q ≃ K_v`, continuous in
  both directions, such that for every `z ∈ GL_n(L_q)` the map `Φ` sends the
  adelic point of `W` whose component at `v` has `κ`-coordinates `e(z)` at
  `i` and one elsewhere, and whose other components are one, to the finite
  adelic matrix with component `z` at `q` and one elsewhere.
* `splitWeilNormProjection`: let `σ` be a `K`-algebra automorphism of `L`
  whose local extension `localGalois K L σ (Sum.inr v)` to `E_v` corresponds
  under `cSplit` to the cyclic shift `splitCyclicShift K_v (m + 1)` of the
  coordinates. Then there are a place `q` of `L` above `v` and a ring
  isomorphism `e : K_v ≃ L_q`, continuous in both directions, such that for
  every `x ∈ W(𝔸_K)` the component at `q` of `Φ` of the ordered product of
  the images of `x` under the adelic automorphisms attached to
  `unitGaloisAut K L (cyclicBaseGroup K n) σ ^ k`, `0 ≤ k ≤ m`, is the image
  under `e` of the ordered product `κ(x_v)_0 κ(x_v)_1 ⋯ κ(x_v)_m`.
* `splitWeilUpperCuspidalSlice`: under hypotheses 2 and 3 and the vanishing
  of the constant terms of `ψ_i` for a given `i`, there is a place `q` of
  `L` above `v` such that for all `x, y ∈ GL_n(𝔸_L)` the function
  `g ↦ f(x · ι_q(g) · y)` on `GL_n(L_q)` has vanishing constant terms, where
  `ι_q(g)` is the finite adelic matrix with component `g` at `q` and one
  elsewhere.

## Proof

`splitUpperPlaceCoordinates` attaches to `cSplit` a bijection between the
places of `L` above `v` and the indices in `Fin (m + 1)`, together with
continuous isomorphisms `K_v ≃ L_q`, such that the component at `q` of the
tensor comparison `finiteTensorMap` is the coordinate of `cSplit` at the
index of `q` followed by the isomorphism. With
`cyclicWeilAdelicMap_finiteProjection` this gives a private lemma: the
component of `Φ(x)` at `q` is the image in `GL_n(L_q)` of the
`κ`-coordinate of `x_v` at the index of `q`.

For `splitWeilLocalInsertion`, `q` is the place with index `i`. The two
sides are compared place by place. The infinite components of `Φ` of the
inserted point are one by `cyclicWeilAdelicMap_infiniteProjection`, because
its components at the infinite places of `K` are one. At `q` the private
lemma gives `z`; at another place above `v` it gives the coordinate at
another index, which is one; and at a place of `L` not above `v` the
component is one because the component at the place of `K` below is one.

For `splitWeilNormProjection`, `q` is the place with index zero. The
hypothesis on `σ` gives, by induction, that the powers of the local Galois
automorphism correspond to the powers of the cyclic shift, so the local norm
`cyclicNorm` corresponds to the norm for the shift. The private lemma,
`localPointsEquiv_atPlace_norm` and `splitGLCoordinates_norm_zero` (the
coordinate at zero of the shift norm is the ordered product of the
coordinates) give the formula.

For `splitWeilUpperCuspidalSlice`, take `q` and `e` from
`splitWeilLocalInsertion` for the index `i`. The map `Φ` is the underlying
map of a group isomorphism `W(𝔸_K) ≃ GL_n(𝔸_L)`
(`generalLinearWeilAdelicTwist`), so the two translations are `Φ(x)` and
`Φ(y)` with `x, y ∈ W(𝔸_K)`, and `ι_q(g) = Φ(ofPlace z)` where
`z ∈ W(K_v)` has `κ`-coordinates `e(g)` at `i` and one elsewhere. By
hypothesis 2 the slice at `g` is the value of the tensor at
`x · ofPlace z · y`. The `κ`-coordinates of the component at `v` of this
point are `κ(x_v)_j κ(y_v)_j` for `j ≠ i` and `κ(x_v)_i e(g) κ(y_v)_i` for
`j = i`. The exterior factor takes the value `exterior(x y)`: the image of
`ofPlace` is the subgroup of adelic points with trivial components away
from `v`, which is normal, so `x · ofPlace z · y = x y · ofPlace b` for
some `b`, and hypothesis 3 applies. The slice is therefore a constant
multiple of `g ↦ ψ_i(κ(x_v)_i e(g) κ(y_v)_i)`. Two-sided translates of a
function with vanishing constant terms have vanishing constant terms, and
`cuspFormFieldTransport` transports the property across the continuous
ring isomorphism `e`.

`splitWeilCuspidalFactor` proves the statement by applying
`weilRadicalVanishing` at the place `q` to the conclusion of
`splitWeilUpperCuspidalSlice`.

## Sources

The statement is an internal auxiliary result. It expresses the use of a
cuspidal function at a split finite place in the simple trace formula for
the Weil restriction: Arthur–Clozel (1989), Ch. 1, §4, and
Henniart–Lemaire (2011), I.6.7. The identification of the local points of
the Weil restriction at a split place with a product of copies of
`GL_n(K_v)`, under which the Galois automorphism becomes a cyclic shift and
the norm becomes the ordered product, is Arthur–Clozel (1989), Ch. 1, §5.
