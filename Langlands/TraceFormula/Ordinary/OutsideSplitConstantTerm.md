# Normalized constant terms for the adelic upper Borel

For the split torus contribution to Arthur, *A stable trace formula I*,
§3, pp. 42–45, the kernel trace acts as a test of the inducing
character. This module identifies that test with the ordinary normalized
constant term. It uses the upper Borel of $\mathrm{SL}_2$ over a number
field $F$, the chart `Upper.testChart` attached to test compacts with
maximal compact at infinity, and an ordinary Hecke test $f$.

## Measures

For an Iwasawa chart $I$, fix left Haar measures $dg,dm$ on the ambient
group and the Levi. Write $\nu$ for `I.radicalMeasure dg dm`.
`InducingKernel.marginal_spec` gives the normalization for a prescribed
Haar probability $dk$ on $K$. With $du$ the first marginal of $\nu$,
the measure $du$ is left Haar and $\nu=du\otimes dk$. Indeed,
`IwasawaChart.radicalMeasure_spec` gives a product decomposition
$\nu=du'\otimes dk'$. Haar uniqueness gives $dk'=c\,dk$ with $c>0$.
Taking the first marginal of $(c\,du')\otimes dk$ gives $c\,du'$.

`Upper.compactMeasure` uses `compactHaarProbability`. The ambient and
torus measures are each `Measure.haar`. `Upper.unipotentMeasure` is the
first marginal above. `measure_eq` and `iwasawa` show that the resulting
product is the prescribed one and that $(m,u,k)\mapsto i(m)uk$ carries
$dm\otimes du\otimes dk$ to $dg$.

## Tests and operators

By `density_eq_sqrt` the density in `torusTest` is
$\delta_B(m)^{1/2}$. Applying `InducingKernel.descend_eq_constantTerm`
with `measure_eq` gives `torusTest_eq`,
\[
 f_B(m)=\delta_B(m)^{1/2}\int_{U\times K}
           f(k^{-1}i(m)uk)\,du\,dk .
\]
This compactly supported continuous torus test is adelically smooth
by `smooth_test`.

For a Hecke character $\chi$ and $x\in\mathbb R$, put
$\chi_x=\texttt{onAdeles (twist χ x)}$. `normalizedOp` specializes
`inducedOp` to these measures and density. For a continuous section with
$\phi(i(m)ug)=\delta_B(m)^{1/2}\chi_x(m)\phi(g)$,
`normalizedOp_section` applies `InducingKernel.operator_section` to show
that the operator sends its restriction to the class of
$k\mapsto\int_G f(g)\phi(kg)\,dg$. By `inducedOp_trace` and `torusTest_eq`,
the operator is trace class and its trace is
$\int_M f_B(m)\chi_x(m)\,dm$. The trace here is on the full compact
$L^2(K,dk)$ space. The section formula concerns restrictions of continuous
sections and does not require a Hilbert space realization of the induced
representation.
