# Translation on an ordered pair of radicals

The two parameters in Arthur, *A stable trace formula I. General expansions*,
§3, (3.7), correspond to successive twists of the outside classes. This
module derives the addition law on the Euler polynomials used in the
ordered ratio.

For a fixed family of weight tests, the character values prescribed in
`TwistMap` depend on residue norms and scales. The Lie decompositions in
`RadicalPair` also depend only on the tests. Thus both data can be used
for a new family on the same places by `rebase`. Given a functional t
whose central elements are unitary, `translated` uses `twistFamily` to
multiply each Frobenius class by the element at t.

With injective signed vectors, `pairPolynomial_lift` computes the
polynomial with any Frobenius lift and any central element giving the
prescribed weight values. It uses the determinant formula for the signed
weight space decomposition. `pairPolynomial_congr` shows independence
of the twist and radical choices when the parameters agree on the active
set. For the addition law only the character values have to multiply.
`TwistMap.eval_mul` proves this by exponential addition.

For a second functional u, choose the lift $xz_t$ in the translated
class. The action after the second twist is conjugation by
$(xz_t)z_u=x(z_tz_u)$ on the same Lie intersection. This proves
`pairPolynomial_translated` at every place, giving
`orderedRatio_translated` by substitution. This identity of the defined
ratios does not require, or supply, analytic continuation.
