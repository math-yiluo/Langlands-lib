# Restricting an inner comparison to the stable subgroups

Fix an `InnerComparison` from \(i:I\to G\) to the geometric stable
subgroup at \(q\) in a quasi-split chart \(L\). Write \(e\) for its
ambient isomorphism and \(j:J\to G^*\) for the inclusion of a descended
`StableModel` at \(q\). Suppose \(i\) is closed.

`InnerComparison.subgroupIso` constructs an isomorphism
\(f:I_{\bar F}\simeq J_{\bar F}\) with
\(j_{\bar F}f=e i_{\bar F}\) and inner Galois discrepancy. Both
composites into the target group before identification of the domains,
\(e i_{\bar F}\) and \(j_{\bar F}\), are closed subgroup inclusions
with the same subgroup functor as image. The isomorphism is
`IsClosedSubgroup.sourceIsoOfRangeEq` for this equality. The lemma
`square` evaluates the commuting square on geometric points using
naturality of `baseChangeCoeffEquiv`.

For each \(\sigma\), the subgroup discrepancy of `InnerComparison`
uses a point \(c_\sigma\) of `L.I q`. The lemma `lift_mem` uses the
geometric image condition of the descended model to write that point
as \(j(y)\) with \(y\in J(\bar F)\). Apply the discrepancy formula
to \(i(x)\), commute both rational inclusions with Galois and use
the square. Injectivity of \(j\) on geometric points gives
\[
 f(\sigma x)=y\,\sigma(f(x))\,y^{-1}.
\]
The conclusion gives a conjugator for each \(\sigma\) separately.

The auxiliary `reverse_discrepancy` applies to any geometric
isomorphism with this kind of discrepancy. If \(c\) is a conjugator
for \(e\), then \(e^{-1}(c^{-1})\) works for the inverse isomorphism.
Applying \(e\) to the desired equation reduces it to cancellation.
