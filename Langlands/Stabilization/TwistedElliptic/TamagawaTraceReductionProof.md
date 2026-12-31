# Recovering the absolute gauge volume by simple trace tests

`tamagawaTraceReduction` proves
[`TamagawaTraceReductionStatement`](TamagawaTraceTests.md). It takes the
semisimple local estimate, the quasi-split volume calculation and the
paired trace tests as hypotheses. The proof constructs a product-normalized
level, computes its rational covolume by dimension induction and gives the
required level and domain for
[`SimplyConnectedTamagawaOneStatement`](SimplyConnectedTamagawaOne.md).

## The scale of the adelic measure

Start with any [gauge level](RationalGaugeLevels.md) of a semisimple group.
Write \(m\) for the pushforward of its Haar measure, \(K\) for the rectangle
and \(d\) for the dimension. Divide each local mass by the additive Haar
mass of the closed unit ball to get \(a_p\). Both masses are positive and
finite by compactness and the neighborhood condition. With this convention
finite integral coordinate boxes have mass one. The additive covolume per
coordinate used in the statement is

\[
 c_F=\frac{\sqrt{|\operatorname{disc} F|}}{2^{r_1}(2\pi)^{r_2}}.
\]

As explained in the [normalization of the statement](SimplyConnectedTamagawaOne.md),
this takes the mixed lattice covolume \(2^{-r_2}\sqrt{|\operatorname{disc}F|}\)
and divides it by the Lebesgue unit ball masses \(2^{r_1}\pi^{r_2}\).
The Lean proof uses this given constant and proves its positivity from the
nonzero discriminant.

By `SemisimpleGaugeEstimateStatement`, \(|a_v-1|\) at finite places is
bounded outside a finite set by \(Cq_v^{-2}\). The majorant is summable by
[`HeckeEulerProduct.summable_absNorm_rpow`](../../Global/Factors/HeckeEulerProduct.md).
Including the finitely many infinite places gives summability of the full
family \(a_p-1\). `GaugeLevel.exists_positive_product` applies summability
of \(\log(1+(a_p-1))\) and exponentiates to get a positive product \(L\).
This gives `HasProd` over finite sets of places, with no chosen ordering.

`GaugeLevel.exists_productNormalized` multiplies the adelic Haar measure
by
\[
 k=\frac{L}{m(K)c_F^d}.
\]
The old and new measures are mutually absolutely continuous. Their
fundamental domains therefore agree, and every strip mass scales by \(k\).
Keeping all the local data and the rectangle fixed now gives exactly
\(L=(km)(K)c_F^d\). To obtain a starting level, `exists_normalized_level`
uses `affineLinearEmbeddingStatement`, a finite basis of the Lie kernel and
[`exists_gaugeLevel`](RationalGaugeRectangle.md) with initial strip mass one.

For a semisimple group, `IsSemisimple.subsingleton_rationalCharacters`
gives trivial character torsion, and all character logarithms vanish.
The strip is the whole group. Thus `GaugeLevel.domain_mass` identifies the
real mass of every rational fundamental domain with the level's strip
covolume \(t\), which is positive. In particular the domain mass is finite.

## Separating the two spectral contributions

Consider the two [test families](TamagawaTraceTests.md). Integrating the
constant identity term on the respective domains gives \(t\) or \(t_0\)
times the common evaluation at one. The remaining integrals cancel by
the matching hypothesis. Hence for \(P_{b,n}(x)=(1-(x-b)^2)^n\),

\[
 (t-t_0)\int P_{b,n}\,d\nu
 =\sum_i c_i P_{b,n}(s_i)-\sum_i c'_i P_{b,n}(s'_i).
\]

`tracePeak_separation` treats this scalar identity. The polynomials are
bounded by one on the unit interval and tend pointwise to the indicator
of \(\{b\}\). Since \(\nu\) gives every singleton mass zero, dominated
convergence makes the integral tend to zero. For each absolutely
summable sequence of coefficients, dominated convergence for series
gives the sum of the coefficients on the fibre over \(b\). The two fibre
sums must therefore agree for every \(b\), even for spectra with repeated
parameters. `HasSum.tsum_fiberwise` sums these equalities to identify the
two totals. Taking \(n=0\) gives \(t=t_0\), since the polynomial is then
one and the measure has mass one.

## Induction and the fundamental domain

Induct on \(d\) for all product-normalized levels on simply connected
groups over the fixed number field. The quasi-split case uses
`QuasiSplitGaugeVolumeStatement` directly. Otherwise
`quasiSplitInnerFormExistence` supplies a model, and
`QuasiSplitInnerForm.isSimplyConnected_model` preserves simple
connectedness. Choose a product-normalized level there. Apply
`KottwitzGaugeTraceTestsStatement` with the induction hypothesis and
[`numberFieldHassePrinciple`](../../GroupScheme/Rational/NumberFieldHassePrincipleProof.md),
which includes type \(E_8\). `GaugeLevel.covolume_eq_of_tests` identifies
the two strip covolumes, and the quasi-split calculation gives one.

Finally pick the domain supplied by `IsCovolume` for a product-normalized
level of the original group. Its real mass is one by the induction and
`GaugeLevel.domain_mass`. Positivity of this real value excludes infinite
mass, so converting back gives mass one in the extended nonnegative reals.
The local product equality is unchanged.
