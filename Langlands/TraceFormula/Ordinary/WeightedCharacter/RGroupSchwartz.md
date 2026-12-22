# Continuous R-group traces on central Schwartz tests

`RGroup.SchwartzStatement` extends the left side of Arthur,
*On elliptic tempered characters*, Acta Math. 171 (1993), §2,
pp. 87–88, (2.3), from compact lifts to central Schwartz tests in
the setting of compact open levels. The extension criterion below is
derived from matrix coefficient estimates and finite-dimensional
compression of the integrated operator.

Let \(G\) be a second countable locally compact Hausdorff group with
Borel measurable space, \(\rho\) a unitary representation on a Hilbert
space \(H\), and \(R\) the finite cover action. Use a packet \(q\)
and the `IntertwiningBasis` hypotheses of `RGroupPacket`.

## Analytic assumptions

`SchwartzData` gathers the following hypotheses.

* \(C\) is a closed central subgroup and \(\rho(z)=\zeta(z)I\) on \(C\)
  for a circle character \(\zeta\). The Haar measures \(\mu,\mu_C\)
  and the measure \(\nu\) on the Borel space \(C\backslash G\) are
  compatible. The statement also requires \(\mu_C\) to be regular and
  right invariant.
* \(\Xi>0\) and the continuous height \(\sigma\ge0\) is left \(C\)-invariant,
  bi-invariant under some compact open \(K_0\), and has every sublevel
  contained in \(CD\) for some compact \(D\). For some real \(s\),
  \(\Xi(g)^2(1+\sigma(g))^{-s}\) is integrable against \(\nu\), evaluated
  at \(g=\texttt{Quotient.out}(C g)\). With invariant weights the
  choice of representatives has no effect.
* For each compact open subgroup \(K\), \(H^K\) is finite dimensional.
  For \(x,y\in H^K\), the coefficient
  \(|\langle x,\rho(g)y\rangle|\) is bounded by \(M\Xi(g)\) uniformly
  in \(g\), for some nonnegative \(M\) depending on \(K,x,y\).

## Assertion

For each element \(r\) of the finite cover there is a unique continuous
complex linear functional \(L_r\) on `CentralSchwartz Ξ σ C ζ`
with the following property. For every test \(f\) in that space
and every continuous compactly supported \(F\) with
\[
 f(g)=\int_C F(zg)\zeta(z)\,d\mu_C(z),
\]
the operator \(R(r)A_F\) is trace class and
\[
 L_r(f)=\operatorname{tr}(R(r)A_F),\qquad
 A_F x=\int_G F(g)\rho(g)x\,d\mu(g).
\]
On arbitrary Schwartz tests this is an extension as a distribution.
The operator assertion concerns the compact lifts. The hypotheses on
coefficients and weights must be verified for any particular local
induced representation to which the statement is applied.
