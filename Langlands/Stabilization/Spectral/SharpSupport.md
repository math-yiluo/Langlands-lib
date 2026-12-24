# Global support of a projected trace

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
volume II, X.6.3, pp. 1223–1224, the lemma on nonvanishing is first
reduced to a set of places \(V\) satisfying (1). `SharpSupportStatement`
isolates the argument at such a set of places.

Let \(H\) be the restricted product of the local sharp groups in
`Sharp.GlobalAction`. The input `Sharp.TraceAction` consists of a complex
space of tests with an action \(\rho\) of \(H\) and a linear functional \(L\).
The operators commute, the image of \(G(\mathbb A_F)\) acts through
\(\omega^{-1}\), and \(L\) is invariant under the diagonal rational sharp
points. The coefficients \(a\mapsto L(\rho(a)f)\) are continuous on each
local factor. These are hypotheses on the action and trace. In particular,
the passage to an enlarged space for the discrete trace, where rational
conjugation need not preserve the chosen maximal compact at infinity, is
external to this statement.

For `Projected` the test \(f\) is fixed by the outside compact and has
eigencharacter \(\xi_u^{-1}\) at each \(u\in V\), where \(\xi_u\) extends
the local character. Under (1), if \(L(f)\ne0\), precisely one
\(\chi\in\mathcal C(V)\) has these \(\xi_u\) as components. The statement
also gives the formula
\[
  L(\rho(x)f)=\chi(x)^{-1}L(f)\qquad(x\in H)
\]
for that extension. In particular, the absence of an extension forces
vanishing. This formulation allows the translated trace itself to recover
the character.
