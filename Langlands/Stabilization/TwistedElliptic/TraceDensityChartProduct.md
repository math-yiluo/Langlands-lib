# Positive local volume limits in matrix charts

`TraceDensity.Chart.HasVolumeLimit` records a positive real number \(b\)
with
\[
 \lim_{r\downarrow0}
 \frac{m(c.\mathrm{param}(B_r))}{\nu(B_r)}=b.
\]
Here \(B_r\) is a ball about zero in \(K^d\), \(m\) is a measure on the
subgroup itself and \(\nu\) is a measure on the parameter space. This
coefficient depends on the measures as well as the chart. The trace
Gram determinant is used here only through its nonvanishing.

The main local calculation `hasStrictProduct` applies to the charts in
`AdelicTransport` over a complete nontrivially normed field. Assume the
ambient group is topological, the matrix map \(M\) preserves one and
multiplication, and the chart has nonsingular Gram matrix. Write \(f\)
for the parametrization. Its restriction to the chart ball is an open
embedding, so \(f\) is continuous at zero, is locally injective and
sends neighborhoods of zero to neighborhoods of the identity.

Use the recovery function \(g\) from `Chart.exists_retraction` and set
\[
 p(x,y)=g(M(f(x))M(f(y))).
\]
Since \(f(x)f(y)\) lies in the image of the neighborhood where recovery
holds for all sufficiently small inputs, \(f(p(x,y))=f(x)f(y)\) there.
The matrix product has strict derivative \(D x+D y\) at \((0,0)\),
where \(D\) is the differential of the matrix parametrization. The
derivative of \(g\) is a left inverse to \(D\), giving addition as the
strict derivative of \(p\).

For Borel additive Haar measure and s-finite Borel left Haar measure
on the second countable subgroup, `exists_volumeLimit_of_control` applies
the small-ball limit theorem on a proper parameter space. The estimates
in `TraceDensityStrictProduct` then yield `exists_volumeLimit_ultrametric`
for a proper ultrametric parameter space and
`exists_volumeLimit_archimedean` when \(K\) is a finite dimensional
real normed space.
