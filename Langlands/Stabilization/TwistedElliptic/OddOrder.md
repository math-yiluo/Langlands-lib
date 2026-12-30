# Odd orthogonal forms and localization orders from dimension five

For a nondegenerate scalar quadratic form on \(F^{2m+1}\) in
characteristic zero, `oddOrthogonalIso` identifies its determinant-one
group over the algebraic closure with `OddOrthogonalMatrix.groupScheme`
on \(m\) hyperbolic planes and one line.

The split form has trivial polar kernel because two is nonzero. Reindex
it by a bijection from the line and the two blocks of \(m\) coordinates
to `Fin (2 * m + 1)`. The polar matrix stays invertible under this ring
isomorphism. Apply `scalarNormOneGeometricIso` to the given form and the
reindexed split form. Compose with the inverse of `reindexGroupIso`
after extending scalars and with `OddOrthogonalMatrix.baseChangeModelIso`.
This construction works also for \(m=0,1\).

Connected reductivity follows by reflection from the odd split model.
Together with `reductive_scalarEven_normOne` this proves
`reductive_specialOrthogonal` for every positive dimension in
characteristic zero.

Over a number field, `shaOrder_of_oddOrthogonalForm` applies to every
connected reductive group geometrically isomorphic to the split odd
model for \(m\geq 2\). The model is adjoint by
`TypeBNumbering.isAdjoint_groupScheme`, and adjointness descends. Thus
`hasse_of_adjoint` gives the Hasse principle. By
`trivial_of_oddOrthogonal` the Galois action on the algebraic fundamental
group is trivial. The localization order identity follows by
`shaOrder_iff_hasse_of_trivial`.

Finally `shaOrder_of_specialOrthogonal_of_five_le` applies this argument
in odd dimension and `shaOrder_of_evenSpecialOrthogonal` in even
dimension. It gives `HasShaOrder` for every connected reductive group
isomorphic over the number field to the determinant-one group of a
nondegenerate scalar quadratic form in dimension at least five.
`shaOrder_specialOrthogonal_of_five_le` specializes to the form itself,
using the connected reductivity proved above.
