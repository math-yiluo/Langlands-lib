# Geometric tensor tests in restricted spectral coordinates

Let `K` be a number field and `s` a finite set of finite places of `K`. For an affine
group scheme `G` over `K`, open subgroups `U v` of the local point groups `G(K_v)` at
the finite places, a function `b` on the infinite adelic points `G(K_∞)` and
Schwartz–Bruhat functions `f v` on `G(K_v)` for `v` in `s`, the function
`restrictedSpectralTest K s U b f` on `G(𝔸_K)` is

`g ↦ b(g_∞) · ∏_{v ∈ s} f_v(g_v) · 1[g_v ∈ U v for every finite v ∉ s]`,

where `g_∞` and `g_v` are the projections of `g` to the infinite factor and to the place
`v`. This is the form of test to which the restricted cuspidal trace factorization
applies. The two results below say that the matrix tensor tests `GlobalizationTensor.test`
of the geometric comparison, read on the scheme points, are of this form.

## The ordinary group

Let `G = GL_n` over `K`. For a continuous compactly supported function `b` on
`GL_n(K_∞)` and Schwartz–Bruhat functions `f v` on `GL_n(K_v)` for `v` in `s`,
`baseRestrictedSpectralTest` is the equality of functions on `G(𝔸_K)`

`test K n s b f ∘ adelicHomeomorph = restrictedSpectralTest K s U (b ∘ infiniteHomeomorph) f'`,

where `adelicHomeomorph` and `infiniteHomeomorph` are the identifications of the adelic
and infinite scheme points with the matrix groups, `U v` is the integral subgroup
`baseSpectralIntegralSubgroup K n v`, and `f' v = baseSpectralFiniteTest K n v (f v)` is
`f v` pulled back to the scheme points at `v`.

## The Weil group

Let `L/K` be a finite extension of number fields, both in one universe, let the rank be
`r + 1`, and let `W` be the Weil restriction of `GL_{r+1}` from `L` to `K`, assumed
affine (an instance hypothesis of the statement). Let `SU` be the set of finite places
of `L` above `s`. `CyclicRestrictedSpectralTestStatement K s L r` says: for every
continuous compactly supported function `b` on `GL_{r+1}(L_∞)` and all Schwartz–Bruhat
functions `f w` on `GL_{r+1}(L_w)` for `w` in `SU`,

`test L (r+1) SU b f ∘ cyclicWeilAdelicHomeomorph = restrictedSpectralTest K s U (b ∘ cyclicWeilInfiniteHomeomorph) f'`

as functions on `W(𝔸_K)`. Here `cyclicWeilAdelicHomeomorph` and
`cyclicWeilInfiniteHomeomorph` identify `W(𝔸_K)` with `GL_{r+1}(𝔸_L)` and `W(K_∞)` with
`GL_{r+1}(L_∞)`, `U v` is the integral subgroup `weilSpectralIntegralSubgroup K L (r+1) v`
of `W(K_v)`, and for `v` in `s` the factor `f' v` is the grouped test
`finiteWeilLocalTensorTest K L (r+1) s f v`, the product of the `f w` over the places
`w` above `v` read on `GL_{r+1}(K_v ⊗_K L)`, pulled back to `W(K_v)` by
`weilSpectralFiniteTest`. The theorem `cyclicRestrictedSpectralTest` proves the
statement.

## Proofs

For the ordinary group, `finiteComponent_adelicHomeomorph` identifies every finite
matrix component of `adelicHomeomorph g` with the image of the projection `g_v`, and
`infiniteHomeomorph_infinite` does the same for the infinite component. The
characteristic function of the integral tail outside `s` in `test` is therefore the
indicator of the set of `g` with `g_v` in the integral subgroup for every `v ∉ s`.

For the Weil group, `weilAdelicFactorEquivalences` gives the infinite component of
`cyclicWeilAdelicHomeomorph g` as `cyclicWeilInfiniteHomeomorph (g_∞)`. The finite part
of the test is `finiteSchwartzTest`, and `weilFiniteGlobalizationTensor_apply` writes it
as the product over `v` in `s` of the grouped local factors at `g_v` times the
indicator of the set of `g` with `g_v` in `localIntegralFamily K L (r+1) v` for every
finite `v ∉ s`. `weilSpectralFiniteTest_apply_grouped` identifies the grouped local
factor with the pulled-back grouped test.

Both results are equalities of functions on the adelic scheme points. Consequently,
for any fixed action of that group and any fixed measure on it, the integrated operator
of the geometric tensor test and that of the restricted spectral test are the same
operator whenever one of them is defined.
