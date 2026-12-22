# Weighted actions and weighted traces on central Schwartz tests

`SchwartzWeightStatement` gives the two weighted characters of Arthur,
*Canonical normalization of weighted characters and a transfer conjecture*
(1998), §2, pp. 4–8, (2.3) and (2.4), as continuous linear functionals
at a fixed unitary parameter under explicit representation-theoretic and
analytic hypotheses. It also states operator norm convergence after
application of the test, and compares the regular formula with the
canonical one as in Lemma 2.1 and Proposition 2.3 there.

Use the group, measures, central character, unitary representation,
`RGroup.SchwartzData` and continuous integrated action \(I\) satisfying
`RealizesLifts` of `SchwartzOperator`. Take a root set \(R\), Levi space
\(a\), subset \(A\) of roots with nonzero restrictions, opposite pairs
\((r_\alpha,s_\alpha)\) and unitary identifications \(N_S\) satisfying
`RankOneTransitions` as in `OperatorNormalization`. Fix a parameter
\(x\in a^*\), using the imaginary-axis coordinates of `AxisContinuation`.
For each compact open subgroup \(J\), each \(J\)-fixed vector \(z\) and
chamber \(S\), assume that \(\Lambda\mapsto N_S(x+\Lambda)z\) is real
analytic at zero.

For a central Schwartz test \(f\), form
\[
 B_S(f,\Lambda)=N_S(x)^{-1}N_S(x+\Lambda)I(f).
\]
The sums with weights \(\theta_S(\Lambda)^{-1}\) of the following two
families have operator norm limits as \(\Lambda\) tends to zero through
the common nonvanishing set.

* The unmodified \(B_S\) give \(U(f)\).
* The `canonicalBlock` family, obtained by multiplying \(B_S\) by the
  relative half shifts of the regularized quotients \(r_\alpha/s_\alpha\)
  over \(A\cap S\), gives \(W(f)\).

For \(x\) in `regularAxis`, the `regularBlock` family using full shifts
of \(r_\alpha\) and half shifts of \(\mu_\alpha=(r_\alpha s_\alpha)^{-1}\)
also gives \(W(f)\).

Both \(U,W\) are continuous linear maps into the bounded operators with
the operator norm, and all their values are trace class. Their traces
are continuous linear functionals on the central Schwartz space. They
are respectively `weight` and `canonicalWeight` computed from the scalar
chamber traces of \(B_S\) at \(x\). If \(a=\mathfrak a_G\), both actions
equal \(I\). Continuity here concerns the test variable at fixed \(x\).
