# Constructing the global character

`sharpSupport` proves `SharpSupportStatement` using factorization (1) of
Mœglin–Waldspurger, volume II, X.6.3, pp. 1223–1224. Write \(f\) for
the projected test and \(L\) for the trace. The commutation, rational
invariance and local continuity used below are hypotheses of
`TraceAction`.

For a sharp adele \(k\) integral off \(V\), `integral_induction` reduces
the assertion \(\rho(k)f\in\mathbb C f\) to the outside compact and the
individual factors at \(V\). Invariance handles the former and the local
eigenconditions handle the latter. Now write \(x=dk\) with \(d\) rational.
Rational invariance removes \(d\) on the left, and commutation moves the
action of \(k\) next to \(f\). Thus there is a scalar \(c_x\) such that
\[
  L(\rho(xy)f)=c_x L(\rho(y)f)
\]
for every \(y\).

If \(L(f)\ne0\), taking \(y=1\) identifies \(c_x\) with
\(L(\rho(x)f)/L(f)\). The formula makes this ratio a monoid homomorphism.
Its values are units because the domain is a group. Inverting the ratio
is essential here. If \(\rho(x)f=a^{-1}f\), then this ratio at \(x\) is
\(a^{-1}\), so its inverse \(\chi\) takes the value \(a\).

The character \(\chi\) is continuous on each local factor by continuity
of the trace coefficients, the embedding of the units in \(\mathbb C\) and
continuity of inversion on the units. The scalar action and
the local eigenconditions identify the restrictions of \(\chi\) to the
original group and the displayed local factors. Rational invariance and
outside invariance give the other two conditions of \(\mathcal C(V)\).
Finally `unique_of_large` identifies any two extensions, so the formula
for the translated trace holds for every extension. Vanishing in the
absence of an extension follows by contraposition.
