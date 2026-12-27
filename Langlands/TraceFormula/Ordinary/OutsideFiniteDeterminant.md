# Finite products of ordered determinants

For a finite set T disjoint from the omitted places V, `Satake.finiteValue`
multiplies inverse Euler polynomials evaluated at $q_v^{-s}$ over T. The
polynomial is `pairPolynomial` on the Lie algebra of the intersection of
the two radicals, formed with a lift of the given Satake class and the
specified central twist. `finiteRatio` divides the values at 0 and 1.
These are the finite factors suggested by removing places from the partial
products of Arthur, *A stable trace formula I. General expansions*, §3,
(3.7)–(3.8). Inverses and quotients use Lean's total field operations,
so at singular points these evaluations alone give no analytic continuation.

The input includes `RadicalPair` at each outside place, a `TwistMap` and
injective signed weight vectors. `pairPolynomial_eq` applies
`denominator_eq_actionOn` to the signed weights on the intersection.
`pairPolynomial_factor` evaluates the product, combining the twist at
zero with the power of the residue norm by the exponential addition law.

For star-compatible tests and a unitary family, `finiteValue_eq` identifies
this product for every complex s with `Chamber.pairL` for `finiteProducts`.
The proof interchanges the finite products over weights and places. For
the reference sign, `finiteProducts_line` computes each translated factor.
For the other sign, `signedL_finite` uses reflection of the line and
`StarCompatible.opposite` at every place of T to conjugate those factors.
The two evaluations give `finiteRatio_eq`. No infinite product or global
finite-order hypothesis enters this identity.
