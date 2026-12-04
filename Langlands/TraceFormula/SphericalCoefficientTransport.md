# Transport of spherical coefficients and integral levels

The product of local zeta integrals uses spherical coefficients at the
split finite places outside the exceptional set in Godement and Jacquet,
*Zeta Functions of Simple Algebras*, LNM 260 (1972), proof of Corollary
13.8, printed pp. 180–181, equation (13.8.1).
`SphericalCoefficientTransportStatement` compares these choices in
equivalent smooth models. If the two normalized rank-one operators come
from the same compact open average for a common Haar measure, their
coefficients agree on the local group.

The equivalence intertwines the integrated actions. If the projection in
the second model is `v ↦ ψ'(v)w'`, the image of the first vector `w` is
`a w'` for a nonzero scalar `a`. Intertwining the two projections also
identifies the transported functional with `a` times the first functional.
The intertwining identity at each group element cancels this scalar from
the coefficient comparison.

`exists_conj_integralOpenSubgroup` compares the levels attached to two
matrix charts for the same completed algebra.
`MatrixAlgebra.exists_unit_conj_of_charts` expresses the change of chart
as conjugation by an invertible matrix. Pulling that matrix back in the
first chart yields a local point whose conjugation carries the level in
the second chart to the level in the first chart. Acting by a conjugating
element and its inverse gives inverse linear maps of the fixed spaces.
