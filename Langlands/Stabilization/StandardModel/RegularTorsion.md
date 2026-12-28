# Testing Laurent identities on regular torsion

An element of a matrix torus is called regular here if it has the same
centralizer in the ambient general linear group as the whole torus.
`regular` proves that a Laurent polynomial vanishing on all regular
torsion points vanishes everywhere.

First, all torsion points suffice to test such an identity. Choose a
single torsion point separating the finite support by `TorsionSeparation`.
All its powers are torsion, so `TorusCentralizer.coefficients` applied
to scalar matrices of size one gives zero for each coefficient.

One may exclude any finite number of equalities of distinct characters
in this test. For one more exclusion, multiply the Laurent polynomial
by the difference of those characters and apply the induction hypothesis.
The difference is nonzero somewhere by character uniqueness. Its values
on products separate into a sum of two terms in the two variables, so
`PolynomialDensity.dense` gives a dense nonvanishing set in the connected
parameter torus. Continuity removes the extra factor. Apply this argument
to the distinct pairs of weights in `TorusCentralizer.regular_weights`.
