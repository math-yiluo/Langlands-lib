# From polynomial radial expansions to boundary eigen-sections

`HasRankOneRadialModes` describes the normalized minimal constant term on a ray. Write \(a(t)=\omega_\alpha(T_0)+t\omega_\alpha(v)\). For each \(t>0\) the hypothesis gives, almost everywhere on the norm-one Levi boundary,
\[
 \sqrt{\delta(a(t))}\, f_P(z(a(t),y))=
 \sum_j e^{-r_jt}\sum_{k=0}^{N_j}\frac{t^k}{k!}\operatorname{res}(\varphi_{jk})(y).
\]
The index set is finite. Each \(\varphi_{jk}\) is a section for a vector \(x_{jk}\) in the untwisted realization of the induced representation. For each \(j\) these vectors are eventually zero in \(k\), \(\varphi_{j0}\) is right invariant under the specified finite level, and \(0<\Re r_j\le d_0\). The elliptic operator for the projected frame acts on the smooth coefficients by
\[
 A x_{jk}=(s+r_j^2)x_{jk}-2r_j x_{j,k+1}+x_{j,k+2}.
\]
This is the coefficient relation for \((A-\partial_t^2)u=su\) in the factorial basis. The expansion and the relation are assumptions here.

`HasRankOneRadialModes.eigenModes` applies [RadialEigenchain](RadialEigenchain.md) to eliminate each positive-degree coefficient by symmetry. The graph of the realized action shows that the section of a zero vector vanishes pointwise. If the constant coefficient survives, the rate is real. In both cases the term reduces to a single exponential with rate \(d_j=\Re r_j\) and a coefficient in the smooth eigenblock of eigenvalue \(q_j=s+d_j^2\).

The compact norm-one quotient of the minimal Levi allows [InducedBoundaryMap](InducedBoundaryMap.md) to carry these coefficients into boundary \(L^2\). Summing the sections in each fiber of \(j\mapsto q_j\) preserves the section property, level and eigenvalue. Since \(d_j=\sqrt{q_j-s}\), summation by fibers gives the same boundary expansion at each positive time, including when several indices have the same threshold.

`canonicalTraceClass_of_rankOneRadialModes` applies [RankOneFormModes](RankOneFormModes.md) in relative rank one with an adapted frame and a realized inducing parabolic for the minimal Levi. At each compact open finite level inside the chosen compact, assume a common origin, positive direction and upper rate bound for such expansions of all the specified unit eigenforms in irreducible residual subrepresentations with \(s\ge1\). The conclusion is `CanonicalDiscreteTraceClass`.
