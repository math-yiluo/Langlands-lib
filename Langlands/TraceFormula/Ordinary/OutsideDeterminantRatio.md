# The normalizing ratio from an ordered family of determinants

This module recovers the ratio at zero and one used in Arthur, *A stable trace
formula I*, §3, p. 42 from the local adjoint Euler polynomials of the ordered
pair. The comparison is at regular weight parameters.

`determinantValue` chooses a meromorphic partial product for given residue norms
and polynomials if one exists, and takes its limit on a punctured neighborhood
of the argument. It returns zero in the absence of a product. No mathematical
value is asserted when the punctured limit fails to exist. `HasPartialL.unique`
identifies any two products on a punctured neighborhood. Thus
`determinantValue_eq` recovers the value of any such product continuous at the
argument. `determinantRatio` takes the quotient of the values at zero and one.

`Satake.pairPolynomial` uses a representative of the given Frobenius class and
the twist for a continuous real linear form. It computes the Euler polynomial
of `RadicalPair.rho` on the Lie algebra of the subgroup intersection.
`TwistMap.separates` turns injective signed vectors into distinct characters.
`Products.pairPolynomial` then applies `Products.pair` for these lifts and
twists, under star compatibility, unitarity and the individual Lie
decompositions of `RadicalPair`.

`Satake.orderedRatio` uses only the residue norms and these polynomials after
the group and twist data are fixed. If the parameters of all active weights
lie in their regular domains, both the original and reflected factors are
continuous at zero and one after translation. `Chamber.pairL_continuousAt`
multiplies their limits. Applying `determinantValue_eq` twice gives
`Satake.orderedRatio_eq`, identifying the determinant construction with the
ordered product ratio at such parameters.
