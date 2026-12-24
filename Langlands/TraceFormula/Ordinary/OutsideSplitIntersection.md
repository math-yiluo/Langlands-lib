# The ordered pair of parabolics in split rank one

Arthur, *A stable trace formula I. General expansions*, §3, p. 42,
defines \(\rho_{Q\mid P}\) on the Lie algebra of the intersection of the
unipotent radicals of \(\widehat P\) and \(\overline{\widehat Q}\).
In the split SL₂ model the positive chamber corresponds to the upper
triangle in the dual, and `opp Q` is the complement of \(Q\) in the
two-root set. `opp_chamber` uses the negative of the regular vector
defining \(Q\) to show this is again a chamber.

`intersection Q P` is the intersection of the two matrix subgroups in
this order. `rho Q P t` restricts conjugation by `torus t` to the matrix
Lie space of that intersection. When the signs agree, the only matrix
simultaneously upper and lower unitriangular is the identity. Every curve
in this intersection is constant, so the Lie space is zero and the Euler
polynomial is 1. For different signs the intersection is `radical P`.
`rho_poly` proves both polynomial identities. The definitions extend to
arbitrary finite sets by testing membership of the positive root.

`pair_product` proves that `pairL χ V Q P u` is the meromorphic partial
L-function of these operators with parameter
\(\chi_v(\varpi_v)q_v^{-iu}\) at each finite place outside \(V\), provided
that \(V\) contains the finite ramification of \(\chi\). In the nontrivial
case it uses `radical_product`. In particular `pairL_opp` expresses the
choice \(P=\overline Q\) in (3.7) by selecting `lowerL` for the positive
chamber \(Q\) and `upperL` for the negative one.
