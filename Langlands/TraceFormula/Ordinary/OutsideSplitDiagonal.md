# The diagonal torus in adelic SL₂

Let \(F\) be a number field. The split torus `SplitDual.group F` has
one coordinate indexed by `Unit`. In `SplitDual.Upper`, `diagonal`
renames this coordinate by the unique element of `ULift (Fin 1)` and
composes with `SpecialLinear.FinSucc.diagonalTorus` for \(n=1\).
Its target `ambientGroup F` is the connected reductive group
\(\mathrm{SL}_{2/F}\).

For an adelic torus point \(m\), put \(a=\mathrm{adelicCoordinate}(m)\).
The continuous matrix comparison `matrix` gives
\[
  \mathrm{matrix}(\mathrm{embed}(m))
    =\begin{pmatrix}a&0\\0&a^{-1}\end{pmatrix}.
\]
Here the inverse is taken in the idèle group before passing to the
adèle ring. To prove `matrix_embed`, first compare the affine unit
coordinates of the reindexed point with its coordinates on the test
scheme. Then pass along the inclusion into \(\mathrm{GL}_2\) and
evaluate the two weights of its diagonal matrix. They are \(1\) and
\(-1\) on the unique coordinate.

For the upper triangular chamber, `density` is `heightDensity` at the
coordinate character with exponent one. By `heightChart_log` its
value is \(\exp(\log|a|_{\mathbb A_F})=|a|_{\mathbb A_F}\),
regarded as a complex number (`density_eq`). This specifies the
weight used in descent without a choice of Haar measures.
