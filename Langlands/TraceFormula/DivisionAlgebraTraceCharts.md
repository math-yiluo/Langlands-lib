# Charts for matching trace tests

The canonical local chart of the general linear group identifies its
integral subgroup with the spherical subgroup in the matrix group. At a
split place of an algebra, the affine point chart followed by the given
algebra isomorphism gives the corresponding identification for the unit
group. The measures in these charts are pullbacks of the same spherical
Haar measure.

`sphericalMatrixTest` uses the equality of the canonical local-field
topology and the matrix-units topology to retain the same Schwartz–Bruhat
function in the matrix-units model. The pullback lemmas identify this
test with the function of the transported Hecke element. They evaluate
both tests at a local point and use the equality of the underlying
matrix-valued chart maps. At infinity, the point chart for the unit
group uses the algebra isomorphism over `InfiniteAdeleRing F`. Its
underlying map is the composite prescribed by
`DivisionAlgebraProductTraceComparisonStatement`.
