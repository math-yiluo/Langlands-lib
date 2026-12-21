# Canonical operator weights on a smooth block

Arthur, *Canonical normalization of weighted characters and a transfer
conjecture* (1998), §2, pp. 4–8, defines the normalized weight in (2.3)
and the µ weight in (2.4), and compares the normalizations in Lemma 2.1
and Proposition 2.3. `OperatorNormalizationStatement` concerns these
limits between two fixed bounded operators. This permits a restriction
to a block on which the shifted family is analytic in operator norm.

Use a root set \(R\), a Levi space \(a\) and a subset \(A\subset R\)
with nonzero restrictions to \(a\). The factors \(r_\alpha,s_\alpha\)
are opposite pairs as in `AxisRatio`. The unitary identifications \(N_S\)
satisfy `RankOneTransitions`. Fix a base parameter \(x\) and bounded
operators \(P,Q\) on the source Hilbert space. For this construction
\(P,Q\) denote operators, not parabolics. Assume that in every chamber
\[
 D_S(\Lambda)=Q N_S(x)^{-1} N_S(x+\Lambda) P
\]
is real analytic at zero in operator norm. This is `block`.

* `canonicalBlock` multiplies \(D_S\) by the product over \(A\cap S\)
  of the relative half shifts of the regularized quotients
  \(r_\alpha/s_\alpha\), with the coordinate conventions of `AxisContinuation`.
* At a regular base parameter `regularBlock` multiplies \(D_S\) by the
  relative full shifts of \(r_\alpha\) and relative half shifts of
  \(\mu_\alpha=(r_\alpha s_\alpha)^{-1}\) over the same roots.

The chamber sums of `block` and `canonicalBlock`, with the inverse
\(\theta_S\) factors of `GMFamilies`, converge in norm through the common
nonvanishing set. Write \(W,W_\mu\) for the respective limits `limitOp`.
At regular base points the sum for `regularBlock` also converges in norm
to \(W_\mu\). In the central case \(a=\mathfrak a_G\) both limits are \(QP\).

For every trace-class \(B\), the test \(I=P B Q\) and both products
\(WB,W_\mu B\) are trace class. Their weighted trace identities are
\[
 \operatorname{tr}(WB)=\mathrm{weight}(T_x),\qquad
 \operatorname{tr}(W_\mu B)=\mathrm{canonicalWeight}(T,x),
\]
where \(T\) is `TraceChambers.traced` with constant test \(I\). Only the
values at the fixed parameter enter here. Thus both traces depend on
the factorization of \(I\) only through \(I\). In an application to
induction the identifications, the factors, and the analytic block
hypothesis must be supplied by the representation theory.
