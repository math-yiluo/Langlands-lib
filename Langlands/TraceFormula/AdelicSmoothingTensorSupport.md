# Factorization and compact-box support for adelic smoothing weights

## Setting

Let `K` be a number field and `G` an affine group scheme over `K`. Write
`G(𝔸_K)` for the adelic points (`AdelicGroupPoints K G`), `G_∞` for the
infinite adelic points (`InfiniteAdelicGroupPoints K G`) and `G_f` for the
finite adelic points (`FiniteAdelicGroupPoints K G`), with the projections
`infinite K G : G(𝔸_K) → G_∞` and `finite K G : G(𝔸_K) → G_f`. For a place
`j` of `K` (`Place K`; an infinite place `w` is `Sum.inl w`, a finite place
`v` is `Sum.inr v`), `atPlace K G j x ∈ G(K_j)` is the component of `x` at
`j`.

For a finite set `S` of places, functions `loc_j : G(K_j) → ℂ` and subgroups
`U_j ⊆ G(K_j)`, `IsAdelicFactorization K S loc U f` says that
`f : G(𝔸_K) → ℂ` is the restricted tensor: for every `x`,

`f(x) = ∏_{j ∈ S} loc_j(x_j)` if `x_j ∈ U_j` for all `j ∉ S`, and
`f(x) = 0` otherwise.

For a measure `μ` on `G_∞` and a function `a : G_∞ → ℂ`,
`positiveConvolutionPower μ a k` is the convolution of `k + 1` copies of `a`
for `μ` (`k = 0` gives `a`). For a function `b : G_f → ℂ`, the adelic
smoothing weight is

`adelicSmoothingWeight K G μ a b k (x) = positiveConvolutionPower μ a k (infinite x) · b(finite x)`.

For a finite set `s` of finite places, `Finset.univ.disjSum s` is the set of
places consisting of all infinite places and the finite places of `s`.

## Statement

`AdelicSmoothingTensorFactorizationStatement K G` asserts the following for
every finite set `s` of finite places of `K`, every family of subgroups
`U_j ⊆ G(K_j)` and of functions `loc_j : G(K_j) → ℂ` indexed by all places
`j` of `K`, every measure `μ` on `G_∞`, all functions `a : G_∞ → ℂ`,
`b : G_f → ℂ` and every natural number `k`. Assume that

1. for every `x ∈ G(𝔸_K)`,
   `positiveConvolutionPower μ a k (infinite x) = ∏_{w infinite} loc_w(x_w)`;
2. for every `x ∈ G(𝔸_K)`, `b(finite x) = ∏_{v ∈ s} loc_v(x_v)` if
   `x_v ∈ U_v` for every finite place `v ∉ s`, and `b(finite x) = 0`
   otherwise.

Then `adelicSmoothingWeight K G μ a b k` is the restricted tensor of the
family `loc` for the set `Finset.univ.disjSum s` and the subgroups `U`:

`IsAdelicFactorization K (Finset.univ.disjSum s) loc U (adelicSmoothingWeight K G μ a b k)`.

No hypothesis is placed on `μ`, `a`, `b`, `loc` or `U` beyond 1 and 2; the
subgroups `U_w` at infinite places `w` play no role.

`adelicSmoothingTensorFactorization` proves this statement; it is the
theorem `adelicSmoothingWeight_factorization_of_product` with its data
quantified. The module also proves the following results.

* `IsAdelicFactorization.support_subset_of_finiteBounds`: let
  `f : G(𝔸_K) → ℂ` satisfy
  `IsAdelicFactorization K (Finset.univ.disjSum s) loc U f`, let `C ⊆ G_∞`
  and let `sets_v ⊆ G(K_v)` for every finite place `v`. If
  `infinite x ∈ C` for every `x` with `f(x) ≠ 0`, and the closed support of
  `loc_v` lies in `sets_v` for every `v ∈ s`, then every `x` with
  `f(x) ≠ 0` satisfies `infinite x ∈ C`, `x_v ∈ U_v` for every finite place
  `v ∉ s`, and `x_v ∈ sets_v` for every `v ∈ s`.
* `IsAdelicFactorization.eq_conjugate_of_atFinitePlace`: let `S` be a finite
  set of places, `v` a finite place in `S`, `a ∈ G(K_v)`, and let `f`, `f'`
  be restricted tensors for the same `S` and `U` and the families `loc`,
  `loc'`. If `loc'_v(y) = loc_v(a y a⁻¹)` for all `y` and `loc'_j = loc_j`
  for every `j ∈ S` other than `v`, then `f'(x) = f(z x z⁻¹)` for all `x`,
  where `z = finitePlacePointInclusion K G v a` is the adelic point with
  component `a` at `v` and component one at every other place.

## Proof

For the statement, the places outside `Finset.univ.disjSum s` are exactly
the finite places outside `s`, so the outside condition of the restricted
tensor is the condition in hypothesis 2. Unfold the smoothing weight and
substitute hypotheses 1 and 2. If the outside condition holds at `x`, the
product over `Finset.univ.disjSum s` splits as the product over the infinite
places times the product over `s` (`Finset.prod_disjSum`); otherwise both
sides are zero.

For `support_subset_of_finiteBounds`, the archimedean condition is the
hypothesis. If the outside condition failed at `x`, the restricted tensor
formula would give `f(x) = 0`. For `v ∈ s`, the point `x` lies in the closed
support of `f`, so `x_v` lies in the closed support of `loc_v`
(`IsAdelicFactorization.tsupport_atPlace`), which lies in `sets_v`.

For `eq_conjugate_of_atFinitePlace`,
`IsAdelicFactorization.conjugate_atFinitePlace` shows that
`x ↦ f(z x z⁻¹)` is the restricted tensor, for `S` and `U`, of the family
obtained from `loc` by replacing `loc_v` with `y ↦ loc_v(a y a⁻¹)`. By the
two hypotheses this family agrees with `loc'` at every place of `S`, so the
two restricted tensors have the same values.

## Sources

The statement is an internal auxiliary result. It records that the test
functions of the simple trace formula are restricted tensors of local
functions, with the unit of the spherical Hecke algebra at almost all
places: Arthur–Clozel (1989), *Simple algebras, base change, and the
advanced theory of the trace formula*, Ch. 1, §4. The convolution powers at
the archimedean places are specific to the smoothing weights of this
Library (`AdelicFixedLevelSmoothing`, `AdelicSmoothingFactorization`).
