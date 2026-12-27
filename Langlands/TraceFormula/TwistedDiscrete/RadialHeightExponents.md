# Radial families from parabolic exponents

`IsSplitHeightLine fam J ψ v u` describes a family in a fixed submodule of
functions on the adelic group. At each $g$, its value at time $t$ is obtained
from $\psi$ by the normalized left action of a positive split point with
character logarithm $b(g)+t v$. The direction is common to all evaluations.
This permits an offset that cancels the height of $g$.

The module derives a one-dimensional consequence of
`AdelicAutomorphicExponentDecompositionProof` for use with `RadialFamilyEquation`.
For a generalized normalized exponent $\lambda$, multiply the normalized action
by the character of parameter $-\lambda$. The definition `HasExponent` gives a
polynomial function of the logarithm with bounded degree. The line restriction
lemma `PolyExpLimit.exists_line_poly` preserves that bound. Undoing the character
contributes a constant $\exp\langle\lambda,b(g)\rangle$ to the polynomial and a
factor $\exp(t\langle\lambda,v\rangle)$ to the summand.

`IsSplitHeightLine.radialFamily` first subtracts the half-modulus parameter
from each unnormalized exponent. It takes the maximum of the finitely many
degree bounds and applies `HasRadialFamily.of_sum` to collect the polynomials
on each fiber of the map $\lambda\mapsto -\langle\lambda,v\rangle$. Thus the
rates in the convention $\exp(-tr)$ are distinct even if restriction identifies
several exponents. Zero coefficients are permitted. The empty sum is covered.

`IsSplitHeightLine.radialFamily_of_automorphic` obtains the decomposition from
parabolic automorphy, the hypotheses on the compact subgroup and its Levi
intersections, and the closed matrix embedding. This result does not impose
square integrability or a sign on any rate.
