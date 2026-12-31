# Geometric exclusion for the rational unitary example

`pairExpansionUnitaryGeometric` proves `PairExpansionUnitaryGeometricStatement`.
The construction is the one in `PairExpansionUnitaryExampleProof`. Here it is
important to retain the Galois involution and the explicit cochain value,
which are existentially hidden by the conclusion of `pairExpansionUnitaryChart`.

Apply `pairExpansionUnitaryArithmetic` and `split_form` to the symmetric
matrix $P=\operatorname{diag}(1,1,1,-1)$ and to the scalar multiple of the
alternating matrix $J$. Descend the duality on the first form. Its square
is trivial by uniqueness of the dual matrix, so `quasiSemisimple_duality`
applies. The second form is quasi-split by `quasiSplit_alternating`.
The two point charts agree under the composite of the first splitting
with the inverse of the second. The Galois laws on the two charts give
`inner_chart` its untwisted and duality cases. This produces $D$ together
with the matrix of the cochain at the chosen involution.

The first point chart identifies geometric points with matrices of
determinant one. It carries the rational twist to the duality defined by
$P$, so `full_one` identifies the full stabilizer with the isometries of
$P$ in this matrix group. The commutant test `unitary_commutant` now
gives the exponent bound used for ellipticity, split regularity and
triviality of the positive twisted centre.

Apply `SpecialPrenormObstruction.unitary_geometric_obstruction` from
`GeometricSpecial` with the same Galois law, cochain matrix and full
stabilizer computation. Its norm test rules out a special point at any
geometric translate of the identity. If a translate were equal to a
special $q$, transporting that witness along the equality would give
`D.GeometricallySpecial 1`, contradicting the test.
