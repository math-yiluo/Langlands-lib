# Unitary normalization after clearing poles

Let \(X\) be a topological space and \(V,W\) complex normed spaces,
with \(V\ne 0\). Suppose that \(\sigma\colon X\to\mathbb C\) is
continuous and that the linear maps \(A_x\colon V\to W\) and
\(B_x\colon W\to V\) are continuous in \(x\) on each fixed vector.
Assume that for \(x\) in a common dense subset one has
\[
  |\sigma(x)|\,\|A_xv\|^2=\|v\|^2,\qquad
  \sigma(x) A_x B_x w=w
\]
for all \(v,w\). No completeness assumption is required.

Write \(u(s)=(s\bar s)^{1/4}\) for `polarScale` using the principal
complex power, and \(\epsilon(s)=s/u(s)^2\) for `polarPhase`.
`BalancedUnitaryStatement` asserts the existence of a unique family
of complex linear isometric equivalences \(U_x\colon V\simeq W\)
satisfying `BalancedUnitary`. This means that \(\sigma(x)\ne 0\),
\(|\epsilon(\sigma(x))|=1\), and
\[
 U_x=u(\sigma(x)) A_x,\qquad
 U_x^{-1}=\frac{\sigma(x)}{u(\sigma(x))} B_x
\]
for every \(x\). Both families are continuous on each fixed vector.
For any map from a real normed space to \(X\), at any point where
the pullbacks of \(\sigma\) and all columns of \(A,B\) are real
analytic, the same holds for the pullbacks of the phase and all
columns of \(U,U^{-1}\).

This is an elementary analytic step motivated by the opposite
intertwining scalar in Waldspurger, *La formule de Plancherel pour les
groupes p-adiques d’après Harish-Chandra* (2003), IV.3, pp. 285, 287,
and the normalization in Arthur, *Canonical normalization of weighted
characters and a transfer conjecture* (1998), §2, pp. 5–8. In the
intended application a common factor \(q\) clears the two operators
and \(\sigma\) continues the quotient of the inverse composition
scalar by \(q^2\). The result fixes a scale once the cleared data
are given. It does not assert independence of the choice of \(q\).
