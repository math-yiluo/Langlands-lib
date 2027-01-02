# Phases in moving twist coordinates

`PhaseRay p f` means that the scalar family \(f(x,t)\) admits
`RayControl` relative to \(p\) and \(|f(x,0)|=1\) at every center.
This combination occurs in the directional quotient used by
`ChamberSplitting.RayFactors` in the comparison of the local families
of Arthur, *A stable trace formula I. General expansions*, §3,
pp. 47–48.

The condition is stable under multiplication, inversion, division,
finite products and passage to the relative value
\(f(x,0)^{-1}f(x,t)\). Indeed, the inverse at the center has norm
one, so `RayControl.inv` applies. The determinant of a `UnitaryBlock`
also satisfies the condition.

For the gamma functions in the archimedean normalization of Arthur,
*Intertwining operators and residues I. Weighted characters*, §3,
(3.2)–(3.4), `PhaseRay.gamma` treats the quotient
\[
 \frac{\Gamma(a+i(u(x)+td))}{\Gamma(a-i(u(x)+td))}
\]
for \(a>0\), fixed real \(d\) and a measurable real \(u\) with
`PolynomialBound p u`. If \(\delta\) is the width from
`gammaPhase.strip`, then \(|t|\leq\delta/(1+|d|)\) keeps
\(u(x)+td\) in that strip for complex \(t\). The bound becomes
\(C(a+|u(x)|+\delta)\), polynomial in the height. Continuity of
the quotient on the real axis supplies the measurable values.
