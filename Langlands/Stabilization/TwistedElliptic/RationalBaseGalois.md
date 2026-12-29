# Galois comparison on the two covers

`TestMaps.base` verifies the `Covers.Base` conditions in
[the aligned product calculation](AlignedFactorization.md) for a diagonal
factorization of the adjusted constant point representing the trivial class.
This is a step in the inner comparison of Labesse, IV.2.1.

For the stable formula choose a lift $l$ of the stable torus factor modulo
the centralizer of the stable image using `Diagonal.stable_inner`. The
translated cochain in the enlargement is the discrepancy by
`RationalGeometric.discrepancy`. Its ratio to the projection of $k_σ l$
centralizes the stable image. Indeed the geometric factor $b_σ$ centralizes
that image and the other ratio commutes with the projection of $k_σ$,
so the two centralizing factors multiply without any residual conjugation.

For the ambient formula `Diagonal.ambient_inner` lifts the residual factor
modulo the ambient center. Its product on the left by the lift of $k_σ$
projects to the discrepancy modulo that center. In each case the relevant
kernel is central by `enlargementCoverKernel`. Thus
[`Conjugates.lift`](CoverTestConjugation.md) applies to the square on tests
and gives the desired formula on geometric adelic points after expanding
the twist. Finally, `Represents` supplies witnesses to the two equations
whose defects `Diagonal.stable_defect` and `Diagonal.ambient_defect` identify
as diagonal. This last argument uses the equations alone.
