# Continuation of the weighted sum on the unitary axis

`AxisContinuationStatement` isolates the scalar continuation argument in
J. Arthur, *Canonical normalization of weighted characters and a transfer
conjecture* (1998), §2, pp. 5–8, Lemma 2.1 and Proposition 2.3. It
starts with an already normalized chamber family and states explicitly
the analytic hypotheses used at the last step of the proposition.

Let \(R\) be a root set and \(a\) a Levi space. Use real dual coordinates
for imaginary parameters \(x\) and displacements \(\Lambda\). Take a subset
\(A\subseteq R\) of roots with nonzero restriction to \(a\). For each
\(\alpha\in A\) assume `IsOppositePair` for the two meromorphic rank-one
factors \(r_\alpha,s_\alpha\). Thus \(r_\alpha\) has nontrivial germ at
every imaginary point and the two factors are conjugate along punctured
imaginary intervals. For fixed \(x\), write
\[
 f_\alpha(t)=r_\alpha(i(x(\alpha|_a)+t)),\qquad
 g_\alpha(t)=s_\alpha(i(x(\alpha|_a)+t)),\qquad
 [h] (t)=h(0)^{-1}h(t).
\]
`regularAxis` consists of the parameters where both factors for every
root in \(A\) are analytic and nonzero at the base point. It is dense.

Suppose the \(r\)-normalized functions \(T_S(x,\Lambda)\) form a smooth
chamber family germ at zero displacement for each \(x\) and are jointly
real analytic at each \((x,0)\) (`AnalyticChambers`). For regular \(x\),
`regularMuFamily` first recovers the unnormalized family by multiplying
by full shifts of the \(f_\alpha\), then applies the half shifts of
\(\mu_\alpha=(f_\alpha g_\alpha)^{-1}\). With
\(t_\alpha=\Lambda(\alpha|_a)\), this gives
\[
 T_S(x,\Lambda)\prod_{\alpha\in A\cap S}
 [f_\alpha] (t_\alpha)[\mu_\alpha] (t_\alpha/2).
\]
For arbitrary \(x\), take \(q_\alpha\) to be the restriction to the same
shifted line of the regularized quotient `axisRatio` of \(r_\alpha\) by
\(s_\alpha\). Then `canonicalFamily` is
\[
 T_S(x,\Lambda)\prod_{\alpha\in A\cap S}[q_\alpha] (t_\alpha/2).
\]
It satisfies `AnalyticChambers` everywhere. Its weighted limit at zero
displacement through the common domain of the chamber denominators
exists for all \(x\). This `canonicalWeight` is real analytic and is the
unique continuous function giving the weighted limit of `regularMuFamily`
at every regular parameter. The comparison concerns the limits of the
sums, without asserting equality of the two chamber formulas. The
construction of \(T\) from intertwining operators and verification of its
analytic hypotheses are separate problems.
