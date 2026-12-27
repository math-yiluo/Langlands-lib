# Scheme realization of a connected complex matrix group and its tori

`matrixScheme` proves `MatrixSchemeStatement`. For a reductive matrix
group equal to its neutral component use the rational point closure scheme
with its inclusion in the general linear group. `MatrixClosure.reductive`
and `MatrixClosure.rep_range` give connected reductivity and the required
matrix image.

`MatrixChart.lift` converts the chart to a monomial matrix torus by
`TorusChart.isMatrixTorus`. For a maximal chart, the equivalence of
maximality conditions in `MatrixTorusChart` allows the use of
`MatrixClosure.exists_isMaximalTorus`. This torus splits over $\mathbb C$.
In the other case, the closure of the charted torus is split. Its inclusion
factors through the ambient closure by containment of subgroup functors.
Composing this factor with a splitting isomorphism gives a monomorphism
from a split torus, hence a closed subgroup. Since the charted subgroup
is algebraic, taking its closure preserves its complex points. In both
cases the points in the range are exactly those whose matrices lie in
the charted subgroup.

`MatrixChart.conjugation` compares the normalizers using
`SubgroupFunctor.normalizer_range_carrier_base_eq_algClosed_points`.
It applies because the torus is smooth and the embedding is closed.
Conjugation then agrees under the matrix representation, and a matrix
outside the ambient group remains outside under conjugation by its
elements. For the centralizer, inner conjugation fixes the inclusion
precisely when it fixes that inclusion on complex points. The converse
uses `hom_ext_of_basePoints` and injectivity of the representation.

Finally `MatrixChart.points` inverts the bijective homomorphism from
torus points to their matrix image and composes with the original
chart. `MatrixChart.lattice` for the composite closed representation
produces the compatible character lattice equivalence.
