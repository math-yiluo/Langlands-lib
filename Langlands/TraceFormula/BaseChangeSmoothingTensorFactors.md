# Smoothing tensors in the actual local matrix coordinates

## Setting

Let `K` be a number field. For a place `j` of `K` (`Place K`; an infinite
place `w` is `Sum.inl w`, a finite place `v` is `Sum.inr v`), `K_j` is the
completion (`placeCompletion K j`). For an affine group scheme `G` over `K`
and a finite set `S` of places, `IsAdelicFactorization K S loc U f` says that
`f : G(𝔸_K) → ℂ` is the restricted tensor of the local functions
`loc_j : G(K_j) → ℂ` and the subgroups `U_j ⊆ G(K_j)`: `f(x)` is
`∏_{j ∈ S} loc_j(x_j)` if `x_j ∈ U_j` for all `j ∉ S`, and zero otherwise.
For a measure `μ` and a function `a` on the infinite adelic points `G_∞`,
and a function `b` on the finite adelic points,

`adelicSmoothingWeight K G μ a b k (x) = positiveConvolutionPower μ a k (x_∞) · b(x_f)`,

where `positiveConvolutionPower μ a k` is the convolution of `k + 1` copies
of `a`. For a finite set `s` of finite places, `Finset.univ.disjSum s` is
the set of all infinite places together with the finite places of `s`.

**Weil side.** Let `L` be a field that is a finite-dimensional `K`-algebra,
`n` a natural number, `W = Res_{L/K} GL_n` (`cyclicWeilGroup K L n`) and
`B_j = K_j ⊗_K L` (`LocalBaseChangeAlgebra K L j`). The group isomorphism
`localPointsEquiv K L n j : W(K_j) ≃ GL_n(B_j)` is the underlying map of the
homeomorphism `localPointsHomeomorph K L n j`, and
`localIntegralFamily K L n` is the family of subgroups of `W(K_j)` equal to
the integral subgroup at finite places and to the whole group at infinite
places. Fix a finite set `s` of finite places, a finite place `v₀`, and a
commutative topological ring `E` (in a second universe) with a ring
isomorphism `eE : B_{v₀} ≃ E` continuous in both directions;
`generalLinearRingEquiv eE` is the induced identification
`GL_n(B_{v₀}) ≃ GL_n(E)`. The finite Schwartz tensor
`weilPlaceTensorTest K L n s v₀ eE hE hE' hTail hInt fixed test` of the
module `BaseChangeFiniteTensorLevels` is defined when
`finiteTensorTail K W s U` is clopen in the finite adelic group (`hTail`)
and the set of finite adelic points integral at every place is compact
(`hInt`), where `U_v = localIntegralFamily K L n (Sum.inr v)`.

Given functions `infiniteTests_w : GL_n(B_w) → ℂ` at the infinite places,
Schwartz–Bruhat functions `fixed_v` on `GL_n(B_v)` at all finite places and
a Schwartz–Bruhat function `test` on `GL_n(E)`, the family
`weilSmoothingMatrixFactors K L n v₀ eE hE hE' infiniteTests fixed test` of
functions on the groups `GL_n(B_j)` is

* `infiniteTests_w` at an infinite place `w`;
* `fixed_v` at a finite place `v ≠ v₀`;
* the pullback of `test` under `generalLinearRingEquiv eE` at `v₀`.

**Ordinary side.** Let `r` be a natural number, `G = GL_{r+1}` over `K`
(`cyclicBaseGroup K (r + 1)`), `localGLEquiv K (r + 1) j : G(K_j) ≃ GL_{r+1}(K_j)`
the underlying map of `localGLHomeomorph K (r + 1) j`, and
`glIntegralFamily K (r + 1)` the family of integral subgroups (the whole
group at infinite places). Fix a finite set `s` of finite places, an element
`v₀` of `s`, a prime `p`, a `p`-adic field `F` and a ring isomorphism
`eF : K_{v₀} ≃ F` continuous in both directions;
`localFieldGL K r s v₀ F eF hF hF'` is the induced identification
`GL_{r+1}(K_{v₀}) ≃ GL_{r+1}(F)`. The family
`ordinarySmoothingMatrixFactors K r s v₀ F eF hF hF' infiniteTests fixed test`
is `infiniteTests_w` at an infinite place `w`, `fixed_v` at a finite place
`v ≠ v₀`, and the pullback of `test` under `localFieldGL` at `v₀`.

## Statement

`WeilSmoothingMatrixFactorsStatement K L n s v₀` asserts the following for
every `E`, `eE` as above, under the hypotheses `hTail` and `hInt`, for every
measure `μ` on `W_∞`, every function `a : W_∞ → ℂ`, every natural number
`k`, every family `infiniteTests`, every family `fixed` and every `test`.
Assume that for every `x ∈ W_∞`

`positiveConvolutionPower μ a k (x) = ∏_{w infinite} infiniteTests_w(localPointsHomeomorph K L n w (x_w))`,

where `x_w` is the component of `x` at `w` (the product is written with
`archimedeanTensorCoordinates`). Then the smoothing weight

`adelicSmoothingWeight K W μ a (weilPlaceTensorTest K L n s v₀ eE hE hE' hTail hInt fixed test) k`

is the restricted tensor, for the set `Finset.univ.disjSum s` and the
subgroups `localIntegralFamily K L n`, of the local functions
`x ↦ factors_j(localPointsEquiv K L n j x)` with
`factors = weilSmoothingMatrixFactors K L n v₀ eE hE hE' infiniteTests fixed test`.

The place `v₀` is an arbitrary finite place. The restricted tensor reads the
family only at the places of `Finset.univ.disjSum s`, so `test` enters only
when `v₀ ∈ s`. No hypothesis is placed on `μ` or `a` beyond the displayed
formula.

`weilSmoothingMatrixFactorsTensor` proves the statement; it is the theorem
`weilSmoothingMatrixFactors_factorization` with its data quantified. The
module also proves:

* `ordinarySmoothingMatrixFactors_factorization`: for a measure `μ` on
  `G_∞`, a function `a : G_∞ → ℂ`, a natural number `k`, functions
  `infiniteTests_w` on `GL_{r+1}(K_w)` at the infinite places,
  Schwartz–Bruhat functions `fixed_v` on `GL_{r+1}(K_v)` at all finite
  places and a Schwartz–Bruhat function `test` on `GL_{r+1}(F)`, if
  `positiveConvolutionPower μ a k (x) = ∏_{w infinite} infiniteTests_w(localGLHomeomorph K (r + 1) w (x_w))`
  for every `x ∈ G_∞`, then
  `adelicSmoothingWeight K G μ a (placeTensorTest K r s v₀ F eF hF hF' (fun v => fixed v) test) k`,
  whose finite function is the tensor over `s` of the restriction of
  `fixed` to `s` with the factor at `v₀` replaced by the pullback of `test`,
  is the restricted tensor, for `Finset.univ.disjSum s` and
  `glIntegralFamily K (r + 1)`, of the local functions
  `x ↦ factors_j(localGLEquiv K (r + 1) j x)` with
  `factors = ordinarySmoothingMatrixFactors K r s v₀ F eF hF hF' infiniteTests fixed test`.

## Proof

Both results apply `adelicSmoothingWeight_factorization_of_product` of the
module `AdelicSmoothingTensorSupport`, which needs the archimedean power to
be the product of the factors at the infinite places and the finite function
to be the restricted tensor of the factors at the places of `s`.

The archimedean hypothesis is the assumed formula: by
`archimedeanTensorCoordinates_apply` the coordinate at `w` of
`archimedeanTensorCoordinates` is the local homeomorphism applied to the
component at `w`, and `atInfinitePlace_eq_atPlace_infinite` identifies that
component with the component at `w` of the adelic point.

The finite hypothesis is the evaluation lemma of the module
`BaseChangeFiniteTensorLevels`: `weilPlaceTensorTest_finite_eq_product` on
the Weil side and `placeTensorTest_finite_eq_product` on the ordinary side
write the finite tensor at the finite part of an adelic point as the
indicator of the points integral at all finite places outside `s` times the
product over `v ∈ s` of the local tests in the matrix coordinates, the test
at `v₀` being the pullback of `test`.

## Sources

The statement is an internal auxiliary result. The test functions of the
global comparison are tensors of local functions with one varying factor:
Arthur–Clozel (1989), *Simple algebras, base change, and the advanced
theory of the trace formula*, Ch. 1, §4, and Henniart–Lemaire (2011),
*Changement de base et induction automorphe pour `GL_n` en caractéristique
non nulle*, I.6.8. The convolution powers at the archimedean places are
specific to the smoothing weights of this Library.
