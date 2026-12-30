# Real smoothness on the central extension

`auxiliarySmooth` proves the real smoothness part of
[AuxiliaryTestsStatement](AuxiliaryTests.md). The variable lies in a left
orbit chart upstairs. The integration parameters \(q=(u,k)\) lie downstairs,
where the proof uses only their topology and the Iwasawa product measure.

## Integrating over a compact space of lifts

`smooth_integral_on_lifts` treats a family \(F(m,q)\) continuous in \(q\)
for each \(m\) and vanishing off a fixed compact set \(W\) of parameters
in a Hausdorff space with a Borel measure \(\nu\) finite on compact sets.
Let \(q\mapsto k(q)\) be continuous and let \(\pi\) be a continuous open
surjection from a locally compact Hausdorff space to the Hausdorff space
containing the values of \(k\). Assume that for every \(a\) above \(k(q)\),
\(F(m,q)=g(m,j(q,a))\), where \(j\) is continuous and \(g\) is jointly smooth
on a product of boundaryless manifolds.

By `compact_lifts` a compact set \(S\) contains a lift of every point of
\(k(W)\). The set
\[
 Z=\{(q,a)\in W\times S : \pi(a)=k(q)\}
\]
is closed in a compact space and projects onto \(W\). The restriction of
the integration measure \(\nu\) to \(W\) is finite. Apply
[compact_measure_lift](CompactLift.md) to the projection to get a finite
measure \(\mu\) on \(Z\). For each \(m\) and continuous weight \(w\),
apply its integral identity to the continuous function \(q\mapsto w(q)F(m,q)\)
on \(W\). Since all lifts give the same test value,
\[
 \int w(q) F(m,q)\,d\nu(q)
   =\int_Z g(m,j(q,a))w(q)\,d\mu(q,a).
\]
The measure and the two continuous parameter maps on the right are fixed
as \(m\) varies. The [compact weighted integral theorem](../../../Analysis/BoundarylessManifoldWeightedIntegral.md)
now gives smoothness. This argument needs no continuous or measurable
choice of lifts.

## The orbit kernel

Fix a Levi point \(y\) upstairs and put \(x=j(y)\). At the translated
point \(my\), let \(a\) be any lift of \(k\). By `AuxiliaryChart.act_lift`
and compatibility of \(j\) with left translation, the argument of the test
is the twisted conjugate of \(i(m)x\sigma(u)\) by \(a\). Using the commuting
actions and \(x b=\operatorname{ad}(x)(b)x\), `orbit_kernel_eq` computes
the left coordinate at \(x\) as
\[
 a^{-1} i(m)\operatorname{ad}(x)(\sigma(u)a).
\]
Use \(a^{-1}\) and \(\operatorname{ad}(x)(\sigma(u)a)\) as two continuous
parameters \(b,c\) in the upstairs group. By `smooth_orbit_kernel` the
function \((m,b,c)\mapsto f((b\,i(m)\,c)x)\) is jointly smooth, since the
inclusion \(i\), multiplication and the test in its left chart are smooth.
The twisted adjoint at the fixed point \(x\) enters only in the continuous
parameter map. Its derivatives are unnecessary here.

Continuity of the test follows by composing its expression in the left
chart at \(x\) with the inverse orbit homeomorphism. Thus
`AuxiliaryChart.continuous_argument` gives continuity in \(q\) downstairs.
Projecting the argument and applying `LeviChart.compact_bounds` bounds
\(u\) in one compact set for all \(m\). Its product with \(K\) gives \(W\).
By `IwasawaChart.isFiniteMeasureOnCompacts_radicalMeasure` in
[CompactProof](CompactProof.md), the Iwasawa measure is finite on \(W\).
Apply the preceding integral formula with this measure and
\(w(u,k)=\chi_0(k)\).

Finally put \(p(m)=\pi_Y(my)\). Projection and the two inclusions give
\(j_P(p(mz))=\pi(i(m))j_P(p(z))\), so
[smooth_root_of_left](SmoothScalar.md) applies to the normalization
factor \(\sqrt{\delta_P(p(m))}\). Multiplying by the smooth integral proves
the assertion in every left orbit chart.
