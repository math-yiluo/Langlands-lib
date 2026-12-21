# Tracing the normalized shifts

Arthur, *Canonical normalization of weighted characters and a transfer
conjecture* (1998), §2, p. 4, constructs the operator family preceding
(2.3) in a fixed picture of induction. `TraceChambersStatement` gives a
sufficient condition for existence and real analyticity of the scalar
weighted limit obtained by taking traces before passing to the limit.

Let \(R\) be a root set and \(a\) a Levi space as in `GMFamilies`.
Write \(X=a^*\) in real coordinates for the imaginary parameters.
For each parabolic chamber \(S\), let \(N_S(x):H\to K_S\) be a unitary
identification from a fixed complex Hilbert space. The intended family
is \(R_{Q\mid P}(\pi_{ix})\) with \(P\) fixed. Let \(I(x)\) be a bounded
endomorphism of \(H\), intended to be the integrated test operator. Set
\[
 U_S(x,\Lambda)=N_S(x)^{-1} N_S(x+\Lambda),\qquad
 T_S(x,\Lambda)=\operatorname{tr}(U_S(x,\Lambda)I(x)).
\]
Lean uses `shift` and `traced` for these families. The arrays extend to
all finite subsets of the ambient space for indexing convenience.

* `RankOneTransitions` requires that \(N_S(x)N_{S'}(x)^{-1}\) depend
  only on \(x(v)\) when the two chambers are adjacent along \(v\).
* `AnalyticFactorization` requires that locally near each \(x\),
  \(I(y)=A(y)BC(y)\) with a fixed trace-class \(B\) and bounded outer
  factors, and that \(C(y)U_S(y,\Lambda)A(y)\) be real analytic in
  operator norm at \((x,0)\) for every parabolic chamber. Only this
  composite needs to be analytic.

Under these hypotheses \(I(x)\) and all shifted products are trace class,
\(T_S(x,0)=\operatorname{tr}(I(x))\), and \(T\) satisfies `AnalyticChambers`.
The sum of \(T_S(x,\Lambda)/\theta_S(\Lambda)\) over parabolics has a
limit `weight` as \(\Lambda\) tends to zero through the common nonvanishing
set of the denominators. This limit is real analytic in \(x\). When
\(a\) is the central space, corresponding to \(M=G\), the limit equals
\(\operatorname{tr}(I(x))\).

The factorization criterion comes from cyclicity and continuity of the
trace pairing. Its verification for a particular induced representation,
and comparison with taking a trace after an operator limit in (2.3),
are separate issues.
