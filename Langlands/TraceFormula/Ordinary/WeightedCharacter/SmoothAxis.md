# Differentiability of weighted traces on the unitary axis

`SmoothAxisStatement` gives a finite-level regularity criterion for the
weighted characters in Arthur, *Canonical normalization of weighted
characters and a transfer conjecture* (1998), §2, pp. 4–8, (2.3)–(2.4),
Lemma 2.1 and Proposition 2.3. It separates the regularity of the
intertwining operators on a finite level from that of the integrated
test. This is useful for a Schwartz test whose matrix entries can be
smooth without being real analytic.

Use the root set \(R\), Levi space \(a\), subset \(A\) of roots with nonzero
restrictions and opposite pairs \(r_\alpha,s_\alpha\) of `AxisContinuation`.
Use unitary maps \(N_S(x)\) satisfying `RankOneTransitions` and write
\(x\in a^*\) in the real coordinates on the unitary axis. Fix a finite
dimensional subspace \(V\) of the source Hilbert space and write \(P\)
for orthogonal projection onto it. Assume

* \(x\mapsto N_S(x)v\) is real analytic for every chamber \(S\) and
  \(v\in V\),
* \(PI(x)=I(x)=I(x)P\), and
* \(x\mapsto\langle v,I(x)w\rangle\) is of class \(C^n\) for all
  \(v,w\in V\).

For the family
\[
 T_x(S,\Lambda)=\operatorname{tr}\big(N_S(x)^{-1}N_S(x+\Lambda)I(x)\big)
\]
the weighted limits `weight` and `canonicalWeight` exist at every \(x\)
and are of class \(C^n\) in \(x\). The order is any order in Lean's
`ContDiff` scale, including smooth and analytic regularity. Holding
\(I(x)\) fixed while varying both the base point and displacement gives
`AnalyticChambers`. On `regularAxis` the limit using the full shifts of
\(r_\alpha\) and half shifts of \(\mu_\alpha=(r_\alpha s_\alpha)^{-1}\)
equals the canonical weight. This identity determines the canonical
weight uniquely among continuous functions on the unitary axis.
