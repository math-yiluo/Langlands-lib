# Radial coefficient equations on inducing forms

`HasRadialFormChain Y X s r φ` expresses the radial coefficient equations on actual functions on the adelic group. The rate has positive real part, and the sequence of square-integrable inducing forms \(\varphi_j\) is eventually zero. With \(A_X=1-\sum_i X_i^2\) acting on the archimedean slices, the required identity is
\[
 A_X \varphi_j=(s+r^2)\varphi_j-2r\varphi_{j+1}+\varphi_{j+2}.
\]
The recurrence is that of [RadialEigenchain](RadialEigenchain.md), obtained by differentiating \(e^{-rt}\sum_j t^j\varphi_j/j!\) twice. Here the equality is pointwise on the group. The norm-one projection can be included in the choice of directions \(X\).

Both transport theorems take `InducedFormSmoothStatement` as an explicit hypothesis and work with any right action satisfying `Y.IsRightAction`. In `ellipticImage_of_inducedForm`, apply that hypothesis at the identity translate to the enveloping element `ellipticElement`. Expanding the squares in the smooth vector representation gives `ellipticVector`. Equality almost everywhere of the Iwasawa restrictions identifies this vector with the specified representative of the differentiated function. The matrix coefficient formula `ellipticValue_row` then gives the weak elliptic equation and smoothness of the rows.

`HasRadialFormChain.exists_sections` uses `inducedRealization` to choose an induced vector represented by each form. The zero form represents the zero vector. The Iwasawa restrictions of the right sides of the recurrence represent the corresponding linear combinations of these vectors by the almost-everywhere rules for arithmetic in \(L^2\). Applying the preceding transport theorem at each index gives `HasRadialEigenchain` and keeps the original functions as continuous normalized sections.
