# Decreasing modes of relatively truncated eigenrows

Fix a represented discrete eigenrow \(f\) and a proper standard parabolic indexed by \(S\). Choose a maximal split torus, a generic cocharacter, relative root reflection data, an Iwasawa decomposition at the minimal parabolic and a bijective restriction of characters there, as in `relativeTruncation`. For each truncation parameter \(T\) and each adelic base point \(g\), consider the function of the relative coroot coordinates
\[
 c\longmapsto \sqrt{\delta_S(c)}\,(\Lambda^{T,S} f)(z_S(c)g).
\]
Here \(z_S\) and \(\delta_S\) are the split point and modular density used by `relativeHeightModes`.

`RepresentsEigenrow.truncated_height_modes` puts all these functions in one finite-dimensional polynomial exponential space with a fixed degree bound. Each exponent \(r\) satisfies `IsDecreasingRelativeMode`, meaning that
\[
 \operatorname{Re} r(c)=\sum_\beta d_\beta\,\beta(H_S(c)),\qquad d_\beta<0,
\]
where \(\beta(H_S(c))\) are `relativeSplitRootCoordinates`. This distinguishes the simple root coordinates used for the sign from the coroot coordinates used to describe the split points.

## Proof

The automorphic representative is invariant under the positive split centre and represents an \(L^2\) vector on the canonical quotient. By `isSquareIntegrableInducedForm_of_isIso` it gives a square-integrable inducing form at the full parabolic. `exists_polynomialOrbits_constantTerm_of_squareIntegrable` gives a finite decomposition of the proper constant term with strict signs. `relativeTruncation_mem_splitOrbitSpace` keeps the same split orbit space for every relative truncation, including when smaller constant terms are nonzero.

`relativeHeightModes.le_of_splitOrbit` restricts the orbit polynomials to `corootHeight` and subtracts the half-modulus parameter from every exponent. Evaluating the character norm formula at the torus point representing \(z_S(c)\) cancels the half-modulus factor and gives the displayed identity. The estimate comparing sums of absolute coordinates ensures that for a nonzero vector in the closed positive chamber, some simple root coordinate is strictly positive. Thus each real part is strictly negative on every such vector.

## Consequence for positive cones

`RepresentsEigenrow.truncated_height_decay` fixes a finite list \(w_j\) of nonzero vectors in that closed chamber. There are \(\ell\in\mathbb N\), \(a>0\) and \(C\ge0\) such that for every \(T\), any profile \(u\) in the corresponding span, and any offset \(b\), a bound by \(M\) on the box with \(0\le t_j\le\ell\) gives
\[
 \left|u\left(b+\sum_j t_j w_j\right)\right|
 \le CM\exp\left(-a\sum_j t_j\right)\qquad(t_j\ge0).
\]
The proof takes half the minimum of \(1\) and all the positive rates on this finite list and applies `exists_polyExp_cone_bound`. The constants are independent of \(T\) and \(g\). The initial bound \(M\) may depend on the profile and offset. The result requires no additional square-integrability assumption on \(u\) and supplies no common rate across eigenrows.
