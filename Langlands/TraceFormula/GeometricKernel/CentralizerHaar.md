# Haar measure on the relative character space

Keep the notation \(N\backslash C\simeq V\) of `CentralizerSection`.
For compatible centralizer, kernel and quotient measures as in
`FlagMeasures`, `parameterMeasure` pushes the height quotient measure
forward under `centralizerChart`. The chart sends a class to its logarithm
for every choice of positive section. Thus the measure on \(V\) is
independent of that choice, with scale inherited from the quotient.

`parameterMeasure_haar` proves this is additive Haar measure for the Borel
structure of \(V\). Regularity on the quotient gives finiteness on
compact sets, and compatibility gives positive mass to nonempty open
sets. Both properties pass through the homeomorphism. Addition of \(v\)
on \(V\) corresponds to right translation by the positive lift
\(\sigma(v)\) on the quotient. Compatibility gives invariance under this
translation.

When \(\omega\) is trivial on \(N\), `parameterDensity` evaluates the
character and the signed flag weight at the lift. For truncation parameter
\(p\), ambient norm-one point \(x\), and regular element \(s\), the identity
`heightWeight_eq_integral` reads
\[
 \operatorname{heightWeight}(\omega,p,x)
 =\int_V \omega(\sigma(v))\,W(p,s,\sigma(v)x)\,d\mu_V(v).
\]
Indeed `heightDensity_mk` allows any representative of the class, in
particular the one given by the inverse chart. The Borel isomorphism
gives the change of variables and `parameterDensity_integrable_iff`,
the equivalence of integrability of these two densities. The identity
uses the Bochner integral convention, without an assertion of
integrability for arbitrary \(p,x\).
