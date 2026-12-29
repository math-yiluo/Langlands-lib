# The modulus of the upper Borel of adelic SL₂

Let \(F\) be a number field. Take an Iwasawa chart \(I\) for
\(\mathrm{SL}_2(\mathbb A_F)\) whose Levi map is `Upper.embed` and
whose radical is `Upper.radical`, as in `OutsideSplitBorel`.
For a Levi point \(m\), write \(a\) for its idèle coordinate.
Then `modulus_eq` and `density_eq_sqrt` give
\[
  \delta_I(m)=|a|_{\mathbb A_F}^2,\qquad
  \mathrm{density}(m)=\sqrt{\delta_I(m)}
\]
with the second equality in \(\mathbb C\). Here \(\delta_I\) is
`I.ordinaryChart.modulus`, defined using the Haar character of conjugation
on the radical.

The homeomorphism `radicalCoordinate` takes the upper right entry.
Its inverse sends \(x\) to the adelic point with matrix
\(\left(\begin{smallmatrix}1&x\\0&1\end{smallmatrix}\right)\).
Both maps are continuous by the affine point comparison for the special
linear group. Multiplication in the radical becomes addition. Conjugation
by the image of \(m\) becomes multiplication by \(a^2\), by the diagonal
matrix formula of `OutsideSplitDiagonal`.

Apply `mulEquivHaarChar_eq_addEquivAddHaarChar_of_triangular` with one
grade. Left translation adds a constant in this coordinate, which
verifies the required independence of the increment. The resulting
additive Haar character is the full idèle norm of \(a^2\) by
`AdelicDiagonalUnipotentModulus.addEquivAddHaarChar_mulLeft_eq_full`,
using compactness of the additive adèle quotient. Multiplicativity
gives the first identity. The second follows from `density_eq` and the
nonnegative square root identity.
