# Pairing a coefficient with a central Schwartz test

`CentralCoefficientStatement` gives the estimate for one matrix coefficient
in a trace calculated on compact open fixed vectors. It combines the
pointwise estimate `HarishChandraSchwartz.norm_le_of_nu` with quotient
integration in `QuotientIntegration.IsCompatible`.

Let \(G\) be a topological group admitting a compact open subgroup,
\(C\) a subgroup, \(\zeta:C\to S^1\) a homomorphism and \(\nu\) a measure
on \(C\backslash G\). Both \(G\) and the quotient have their Borel
measurable spaces. For \(\Xi>0\), \(\sigma\ge 0\) and \(r\in\mathbb R\)
assume the integrability of
\[
 B(q)=\Xi(s(q))^2(1+\sigma(s(q)))^{-r}
\]
with respect to \(\nu\), where \(s(q)\) is `Quotient.out`. This hypothesis
refers to the indicated representatives. When both weights are left
\(C\)-invariant it is independent of the representatives.

Take a continuous \(a:G\to\mathbb C\) such that
\(a(zg)=\zeta(z)a(g)\) for \(z\in C\) and \(|a(g)|\le M\Xi(g)\)
with \(M\ge0\). Then
\[
 L(f)=\int_{C\backslash G} f(s(q))a(s(q))\,d\nu(q)
\]
is an absolutely convergent continuous linear functional on
`CentralSchwartz Ξ σ C ζ`. The integrand is independent of the choice
of representatives by inverse equivariance of \(f\), and
\[
 |L(f)|\le \nu_r(f) M\int_{C\backslash G} B\,d\nu ,
\]
where \(\nu_r\) is the real value of the Schwartz seminorm.

Suppose \(\mu\) on \(G\) and a right invariant measure \(\mu_C\) on \(C\)
are compatible with \(\nu\). Each \(F\in C_c(G,\mathbb C)\) satisfying
\(\int_C F(zg)\zeta(z)\,d\mu_C(z)=f(g)\) gives
\(L(f)=\int_G F(g)a(g)\,d\mu(g)\).
