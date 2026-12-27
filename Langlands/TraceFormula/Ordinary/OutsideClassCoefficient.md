# Translation through the two coefficient limits

This module relates twisting the Frobenius classes to translating the
parameter in the determinant construction for Arthur, *A stable trace
formula I. General expansions*, §3, (3.7)–(3.8). For a Levi space L let
$B=a\cap L^\perp$. Given $y\in a$ with unitary central twist matrices,
write $p_y$ for `translated` at the functional represented by y. Then
`determinantCoefficient_translated` gives

$$r^L(p_y,x)=r^L(p,\operatorname{proj}_B y+x),\qquad x\in B.$$

`finiteDeterminantCoefficient_translated` gives the same identity for the
finite correction on any finite set disjoint from V. Both identities
allow any twist and radical data for the translated family over the same
weight tests. They require injectivity of the signed vectors.

`basePoint` represents the quotient coordinate as a functional on a.
Every active weight belongs to B, so it pairs equally with y and its
projection. `pairPolynomial_add` combines this fact with the addition
law for the ordered polynomials. Substituting at the base functional and
its half shift gives equality of chamber families, hence of the off-wall
limits. Finally `OutsideSplitting.genericCoefficient_add` transports the
second limit using translation as a homeomorphism. It maps both the
neighborhood filter and the residual filter to their counterparts at
the translated point, and is injective, so it also preserves their meet.
The argument compares the definitions using `limUnder` directly. It does
not assert convergence of those limits without further hypotheses.
