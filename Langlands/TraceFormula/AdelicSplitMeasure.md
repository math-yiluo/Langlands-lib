# Product measures in finite adelic decompositions

`splitProductMeasure` pushes the product of the finite set of local
measures and a measure on the complementary factor through
`finiteSetDecompositionFin`. The inverse coordinate formulas identify
preimages of adelic boxes with rectangles, so their masses are products
of the local masses and the mass of the unit subgroup on the complement.

`splitProductMeasure_enlarge` compares two such Haar products for
`S ⊆ T`. It uses the same local measures wherever they occur, with the
additional local measures and both complementary measures of volume one
on the corresponding integral subgroups. Evaluate both measures on
the box with compact identity neighborhoods at `S` and the integral
conditions everywhere outside `S`. The resulting mass is finite, positive,
and the same for both. Haar uniqueness proves equality. This gives
the finite-set counterpart of the volume-one restricted Haar products
in Henniart–Lemaire, II.6.2. [Adelic splitting](AdelicOrbitalSplit.md)
