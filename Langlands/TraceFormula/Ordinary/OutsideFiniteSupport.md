# Finite Euler products as outside coefficients

Arthur's partial products in *A stable trace formula I. General expansions*,
§3, (3.7)–(3.8), give rise to a finite correction when more places are
omitted. This module derives an internal realization of that correction
using the same Satake coefficient as for the full product.

For any finite set T of finite places, `Weight.onPlaces` retains the test
at each place in T and uses the zero weight space elsewhere. It keeps the
scale. The denominator outside T is therefore 1. Places in the original
omitted set V also contribute 1, even if they belong to T.

`EulerBlock.right_nonzero` uses the convergence of the Euler argument to
zero as the real part tends to infinity and the constant coefficient 1.
Taking a common half-plane for finitely many blocks, `hasL_onPlaces`
identifies the Euler product there with `PartialL.finiteEuler` by extending
the finite family by 1. This gives `products_onPlaces` with explicit
continuations `finiteProducts`, and `order_onPlaces` follows from finite
order of finite Euler products.

For a root set, Levi space and reference parabolic, `r_onPlaces` uses
`r_eq` and `finiteCoefficient_eq_partial` to compute the coefficient for
each Levi in the subsystem. On passing from distinct scaled weights to
roots, choosing representatives and using zero spaces on the other roots
commute with restriction to T. Thus `distinct_onPlaces` gives the same
`finiteCoefficient` using `distinctWeights`. No continuation or unitarity
hypothesis on the original infinite product is used in this calculation.
