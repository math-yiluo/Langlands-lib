# Descent of scalar inducing kernels

Let $G=i(M)UK$ be an `IwasawaChart`, with $K$ compact and
$(m,u)\mapsto i(m)u$ a closed embedding. Given a continuous compactly
supported test $f$ on $G$ and continuous complex functions $w,\delta$
on $M$, `InducingKernel.kernel` and `InducingKernel.descend` form

$$
B_w(k,l)=\int_{M\times U} w(m) f(k^{-1}i(m)ul)\,dm\,du,
\qquad
f_\delta(m)=\delta(m)\int_{U\times K} f(k^{-1}i(m)uk)\,du\,dk.
$$

Both are continuous and compactly supported. In fact `support_box`
places all relevant pairs $(m,u)$ in the compact inverse image of
$K\,\operatorname{supp}(f)\,K$, uniformly in $k,l$. The two constructions
then use `QuotientIntegration.compactIntegralFullFactor`.

For second countable Hausdorff $G$, Hausdorff $M$ and s-finite Borel
measures finite on compact sets, `diagonal` proves

$$
\int_K B_{\delta\chi}(k,k)\,dk=\int_M f_\delta(m)\chi(m)\,dm
$$

for continuous $\chi$. The product integrand has compact support by
the same bound. Fubini and the measure-preserving reassociation of the
three factors give the two displayed orders of integration.

This is the scalar integral calculation for parabolic induction in the
spectral expansion of Arthur, *A stable trace formula I*, §3. The
normalization comes from `Local.ConstantTerm.LeviChart.constantTerm`.
For locally compact $G$ and a topological group $M$, if $du\,dk$ equals
the chart's radical measure for $dg,dm$ and $\delta$ is the square root
of its modulus, `descend_eq_constantTerm` identifies $f_\delta$ with
that ordinary constant term at trivial twisting character. The diagonal
identity itself does not require a trace-class hypothesis.
