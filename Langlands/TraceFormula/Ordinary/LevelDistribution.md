# Noninvariant distributions at a finite set of places

The definitions follow Arthur, *A Stable Trace Formula I*, pp. 24–26 and
36–38, on the domain `CentralDatum.Level.space` described in
`ProjectedTests`. A test \(f\) at a level \(L\) has adelic extension
\(f\times u^V\) and a chosen norm-one Hecke lift \(g\) of that extension.

`GlobalInput` specifies a smooth affine group over a number field,
ordinary truncation data (including connected reductivity), a central
datum and a subgroup Γ of the central height kernel \(Z_1\) on which ζ
is trivial. The quotient \(\Gamma\backslash Z_1\) carries a right-invariant
Borel probability measure. In the intended application Γ is the rational
central image. `GlobalInput.J` is the integral of
\(T.\mathrm{normOneJ}(g_z)\zeta(z)\) over this quotient, with
\(g_z(x)=g(zx)\). This uses the geometric truncation value at the Weyl
origin and needs no spectral data for its definition.

`GlobalInput.Spectrum` specifies a family `CentralSeries` of linear
forms on the same norm-one Hecke space and the corresponding archimedean
infinitesimal characters with a Cartan frame. `JAt` replaces the
geometric value in that integral by the sum of those forms at radius
\(t\). It vanishes for \(t<0\). Two levels with equal adelic extensions
give equal values of both distributions because the chosen lifts agree.

The remaining results assume the unrefined spectral equality (2.1) on
every norm-one test, in the form `HasSum` over the cuspidal labels with
total `T.normOneJ`. `J_eq` and `JAt_eq` allow any lift of the extension
by `CentralSeries.projectedJ_congr` and `CentralSeries.projectedJAt_congr`.
The selection of labels by central character and grouping by radius in
`CentralSeries.hasSum_projectedJAt` give

\[
  J(f)=\sum_{t\in\mathbb R} J_t(f),\qquad
  \sum_{t\in\mathbb R}|J_t(f)|<\infty.
\]

`JAtLinear` composes the linear sum on a single selected fibre with the
linear lifting map. The projection formula identifies it with `JAt`.
`JLinear` uses uniqueness of the sum of these linear forms to prove
additivity and homogeneity of `J`.

These conclusions require a realization of the cuspidal terms satisfying
the individual central factorizations in `CentralSeries` and the original
summation identity. They do not establish the refined spectral expansion,
or identify the liftable test domain with the full Hecke space.
