# Arthur's limit after reduction to polynomial logarithms

`Langlands.TraceFormula.Local.ArthurChartLimitStatement` isolates the analytic
step in the construction of weighted orbital integrals at an arbitrary point
of a twisted Levi. It states a sufficient condition for convergence, with a
power bound on the error. No equisingularity condition is imposed on the point.

## The local expansion

Use a nonarchimedean local field \(F\) of characteristic zero equipped with a
nontrivial ultrametric field norm giving a proper metric and the Borel measurable
structure. The split parameters are \(t\in (F^\times)^T\). A radius \(d\)
is any nonnegative real function of \(t\) tending to zero at the identity, as
in `LogGerm.IsRadius`. Fix a bound \(D\) on polynomial degree in the integration
variables.

Let \(S(t)\) be `ArthurData.arthurSum` with the given Jordan decomposition,
rank-one Arthur correction data, centralizer model, orbit measure, character
and Schwartz–Bruhat test. In particular the correction family is taken at
\(\lambda/2\) and the Levi correction is evaluated at zero. Write \(l\) for
the neighbourhood filter at the identity within `offRootWalls`. Assume this
filter is nontrivial, the conclusion of `ArthurApproachStatement` under its
nonzero character hypothesis.

Suppose \(S(t)=g(t)\) eventually in \(l\), where \(g\) is a finite complex
linear combination of functions in `Unramified.chartFunctions d D` from
`Langlands.Endoscopy.Weighted.LogCharts`. Each summand has the form
\[
 \int_K \phi(x)\prod_{\nu\in\Omega}
       L_\nu(\|P_\nu(b(t),x)\|)\,dx.
\]
Here \(K\) is compact in a finite power of \(F\), the measure is additive
Haar, and \(\phi\) is measurable and bounded on \(K\). The finite product
uses either the real logarithm or its absolute value in each factor, with
Lean's value zero for \(\log 0\). The vector polynomials use the supremum
norm. Each is nonzero at some point of \(K\) at parameter \(b(1)\), and its
coordinates have degree at most \(D\) in \(x\) after every specialization of
the parameter. The finite tuple \(b(t)\) satisfies
\(\|b(t)-b(1)\|\le C d(t)\) near one for some positive constant. The index
sets, test and parameter map may differ between summands. The chart hypothesis
concerns the entire sum over Levi spaces and places no separate regularity
condition at one on its individual summands.

## Consequences

For fixed field, parameter torus, radius and degree bound there is an exponent
\(e>0\) valid for all the indicated data. The sum tends along \(l\) to \(g(1)\),
`arthurWeightedJ` equals \(g(1)\), and eventually in \(l\)
\[
 |S(t)-g(1)|\le B d(t)^e
\]
for some \(B>0\) which can depend on the expansion. The value at one is that
of the specialized logarithmic integrals. The expansion need only hold away
from the walls.

## Mathematical origin and scope

Arthur, *The local behaviour of weighted orbital integrals* (1988), Theorem
5.2 and §§6–7, especially (6.3)–(6.4) and Lemma 6.1, reduces the limit for
trivial twisting character to continuity of integrals of products of logarithms
of polynomial norms (`arthur-1988-local-behaviour-weighted-orbital-integrals`).
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.2, p. 186, (2), use this limit with a twisting character
(`moeglin-waldspurger-2016-twisted-stabilization-1`). The assertion here is a
local field consequence of the quantitative `chartFunctions_estimate` in
`Langlands.Endoscopy.Weighted.LogChartsProof`. It uses fixed tests on compact
sets and a controlled parameter map. The geometric reduction to such an
expansion is a hypothesis. In particular the statement does not derive the
expansion from the rank-one data or prove it for every character.
