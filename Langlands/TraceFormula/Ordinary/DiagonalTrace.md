# Diagonal section traces on central test lifts

In Arthur, *A stable trace formula I. General expansions and stabilisation*, §3, pp. 47–49, (3.14)–(3.16), the unitary term contains a discrete part and terms induced from proper Levis. The following internal comparison identifies the character used in that discrete part. It works on any represented Levi at the chosen level and radius.

`SectionFamily.NormalizedDiagonal` imposes the mass-one point norm of `InducingSections.NormalizedAtOne` on the selected section models for induction from the whole Levi at spherical labels. `componentTest_lift` transports the level and the test along the identifications in the global labels. This gives equality of the actual norm-one test functions.

For `ChamberFactorization.DiagonalModel.character`, the local pointed unit vector embeds isometrically into the section space, so that space is nonzero. The Levi inclusion into itself induces the identity on norm-one points. The self-induction theorem therefore identifies the global character with the unweighted operator trace on sections. Compression to outside fixed vectors with identity weight, using the level measure compatibility and the matrix coefficient comparison, identifies this trace with the ordinary local character of the branch.

`LocalSpectrum.SectionFormula.character` uses the section realization and the almost everywhere singleton constituent formula on the same diagonal axis. Its total measure is one, so a parameter satisfying both conditions exists. The diagonal constituent law then identifies the branch with the inside class of the original spherical label.

`InductionParameters.Separated.split_normalized` applies this equality to the split expansion at the ambient group. It separates the projected discrete distribution, the proper inductions contributing to the unitary term and the proper invariant weighted terms. The section formula, relative traces, separation, compatible measures, diagonal norm and discrete estimate on the lifted test are hypotheses.
