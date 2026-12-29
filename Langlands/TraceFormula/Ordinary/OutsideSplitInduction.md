# Outside weights paired with compact picture traces

Let an adelic `IwasawaChart` have Levi group the adelic points of the
split one-dimensional torus. Use an ordinary Hecke test $f$ on the
ambient group and suppose the infinite projection of the chart compact
group lies in the compact subgroup for the archimedean test bound.

`SplitDual.inducedOp` uses the full compact picture kernel of
`OutsideKernelAction` with the Levi Haar measure `Measure.haar`,
s-finite $du$ finite on compact sets, finite $dk$, and weight
$\delta(m)\chi_x(m)$. Here $\delta$ is a continuous scalar density and
$\chi_x$ is the adelic character of the Hecke character $\chi$ twisted
by the unitary norm power at $x$. For the normalized induction calculation
one takes the half modulus and compatible Iwasawa measures as in
`InducingKernel.descend_eq_constantTerm` and `integral_section`.

Over any number field `inducedOp_trace` proves trace class and computes
the trace as `testTransform` of the descended test $f_\delta$, using
`trace_ordinary`. For a supported discrete class, `inducedOp_character`
then identifies this trace with the ordinary character of the twisted
inflation on $f_\delta$ by `twistedModel_trace`. Assuming adelic
smoothness of $f_\delta$, `inducedOp_integrable` proves integrability of
the product of the trace with the outside weight on the quotient axis.
This uses `integrable_outsideAt` and compact support from the kernel
construction.

Over $\mathbb Q$ the same smoothness hypothesis suffices for the
all-radii formulas. Indeed `rational_ordinary` puts every compactly
supported smooth test on this torus into the ordinary test space.
The archimedean compact subgroup is finite by `finite_infinite_compact`,
and commutativity makes the right open level supplied by smoothness
also a left level. Intersecting it with the chosen finite compact open
subgroup gives the required bound.

`inducedTerm` multiplies the compact picture trace by the discrete
coefficient and a weight indexed by the radius and the supported class.
`inducedTerm_eq` identifies it with `totalTerm` on the descended test.
Consequently `inducedTerm_absolute` and `inducedChange_absolute` give
summability of the norm integrals and exchange of summation and
integration for the outside weight and for each splitting term.
`inducedTerm_split` gives the equality of the integrated sums under
enlargement of the finite place set. These follow from `OutsideSplitTotal`
for any additive Haar measure on the quotient axis.

This applies the rank-one outside estimates of Arthur, *A stable trace
formula I*, §3, to a specified scalar kernel. The conclusions require
the chart, and the integral estimates use the stated smoothness hypothesis.
No comparison of traces with a different Hilbert realization is used.
