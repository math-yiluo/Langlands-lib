# Translates of a restricted tensor product with a cuspidal factor

Let `E` be a number field, `G = GL_n` over `E` and `𝔸_E` its adele ring. For a place `v` of
`E` write `ι_v : G(E_v) → G(𝔸_E)` for the insertion of a local point at `v`
(`AdelicGroupPoints.ofPlace`), `x ↦ x_v` for the projection to the place `v`
(`AdelicGroupPoints.atPlace`) and `x ↦ x_∞` for the projection to the archimedean points
(`AdelicGroupPoints.infinite`).

## `AdelicGroupPoints.infinite_ofPlace_finite`

For an affine group scheme `G` over a number field `F`, a finite place `u` and
`g ∈ G(F_u)`, the archimedean part of `ι_u(g)` is trivial: `ι_u(g)_∞ = 1`.

Proof. The archimedean points embed into the product of the points at the archimedean
completions (`InfiniteAdelicGroupPoints.completions` is injective), and the component of
`x_∞` at an archimedean place `w` is the local component `x_w`
(`atInfinitePlace_eq_atPlace_infinite`). The component of `ι_u(g)` at a place different from
`u` is `1` (`atPlace_ofPlace_of_ne`), and an archimedean place is different from the finite
place `u`.

## `hasVanishingConstantTerms_translate_of_factorization`

Let `S` be a finite set of finite places, `φ_∞` a function on `G(E_∞)`, `f_p` a function on
`GL_n(E_p)` for every finite place `p`, and `U_p ⊆ G(E_p)` subgroups. Let `f` on `G(𝔸_E)`
be the restricted tensor product in the sense of `IsAdelicInfiniteFactorization`:

`f(z) = φ_∞(z_∞) · ∏_{p ∈ S} f_p(z_p)` if `z_p ∈ U_p` for all `p ∉ S`, and `f(z) = 0`
otherwise,

where `z_p ∈ G(E_p)` is read as a matrix through `localGLEquiv`. Let `u ∈ S` and suppose
that `f_u` has vanishing constant terms (`Langlands.BaseChange.HasVanishingConstantTerms`:
its integrals over the cosets of the unipotent radicals of the proper standard parabolic
subgroups vanish). Then for all `x, y ∈ G(𝔸_E)` the function

`g ↦ f(x · ι_u(g) · y)` on `GL_n(E_u)`

has vanishing constant terms.

Proof. Put `z(g) = x · ι_u(g) · y`. Since the projections are group homomorphisms and
`ι_u(g)` has trivial components away from `u`, one has `z(g)_p = (xy)_p` for `p ≠ u`,
`z(g)_∞ = (xy)_∞` by the previous lemma, and `z(g)_u = x_u · g · y_u`. As `u ∈ S`, the
condition `z(g)_p ∈ U_p` for all `p ∉ S` does not depend on `g`. If it fails, the function
is identically zero. If it holds, then

`f(z(g)) = (φ_∞((xy)_∞) · ∏_{p ∈ S, p ≠ u} f_p((xy)_p)) · f_u(a · g · b)`

with the matrices `a = x_u` and `b = y_u`. Vanishing of constant terms is preserved by left
and right translation and by multiplication by a constant
(`HasVanishingConstantTerms.comp_mul_left`, `comp_mul_right`, `const_mul`), and the zero
function has vanishing constant terms.

This is the hypothesis on the test function in
`GeneralLinearCuspidalTestSpectralExpansionStatement`, verified for the split test functions
of `DivisionAlgebraCuspidalProductTraceComparisonStatement`, whose factor at one place of
`S` has vanishing constant terms.
