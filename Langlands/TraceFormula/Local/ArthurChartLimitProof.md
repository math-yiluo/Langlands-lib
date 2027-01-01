# A power bound and the value of Arthur's limit

`Langlands.TraceFormula.Local.arthurChartLimit` proves
[`ArthurChartLimitStatement`](ArthurChartLimitStatement.md). Write \(S\) for
the whole Arthur perturbation sum and \(l\) for the neighbourhood filter at
one within `offRootWalls`. The hypotheses give a nontrivial filter \(l\)
and an eventual equality \(S(t)=g(t)\) along \(l\), where \(g\) is a finite
complex linear combination of integrals of logarithms of polynomial norms.
The geometric construction of this expansion is outside the proof.

Apply `Endoscopy.Weighted.Unramified.chartFunctions_estimate` with the
`LogChartEstimateStatement` supplied by
[`logCharts`](../../Endoscopy/Weighted/LogChartsProof.md). For a fixed field,
parameter torus, radius \(d\) and degree bound this chooses \(e>0\) before the
groups, test and expansion are specified. For each \(g\) in the span it gives
a constant \(B\) with
\[
 \|g(t)-g(1)\|\le B d(t)^e
\]
near the identity. Since \(d\to0\), the right side tends to zero. Squeezing
the norm gives convergence of \(g\) in the ordinary neighbourhood filter.

Restrict the convergence to \(l\). Eventual equality transfers the limit
to \(S\). Since \(l\) is nontrivial, `Filter.Tendsto.limUnder_eq` identifies
[`arthurWeightedJ`](ArthurWeighted.md), defined as `limUnder l` of \(S\),
with \(g(1)\). Intersect the two eventual sets and use \(d(t)^e\ge 0\) to
obtain
\[
 \|S(t)-g(1)\|\le \max(B,1)\,d(t)^e
\]
along \(l\). This makes the constant positive and keeps the same exponent.
No value of the perturbation sum on the walls is used.
