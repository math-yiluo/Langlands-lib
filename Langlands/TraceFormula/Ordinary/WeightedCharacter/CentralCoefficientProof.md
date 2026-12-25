# Proof of the central coefficient pairing

`centralCoefficient` proves `CentralCoefficientStatement`: the pairing
\(L(f)=\int_{C\backslash G} f(s(q))a(s(q))\,d\nu(q)\), with \(s\) the
representative map `Quotient.out`, converges absolutely, is a continuous
linear functional on `CentralSchwartz Ξ σ C ζ`, satisfies the single
seminorm bound, and agrees with \(\int_G F a\,d\mu\) for every compact
lift \(F\) of \(f\).

**Continuity of the integrand.** Choose a compact open level for \(f\).
Bi-invariance at this level gives local constancy, hence continuity of
\(f\), and its Schwartz seminorm \(\nu_r(f)\) is finite. The equivariance
factors of \(f\) and \(a\) cancel in \(fa\), which is therefore left
\(C\)-invariant. Thus `continuous_out_of_invariant` gives continuity of
\(q\mapsto f(s(q))a(s(q))\) without any continuity assumption on \(s\).

**Pointwise bound and absolute convergence.** At \(g=s(q)\) use
`norm_le_of_nu` and the coefficient bound to obtain
\[
 |f(g)a(g)| \le \nu_r(f)\Xi(g)(1+\sigma(g))^{-r}\cdot M\Xi(g)
 =\nu_r(f)M B(q).
\]
The integrable majorant \(B\) gives integrability of the integrand, and
integrating the pointwise bound gives
\(|L(f)|\le\nu_r(f)M\int B\,d\nu\).

**Linearity and continuity.** Additivity and homogeneity of the integral
make \(L\) linear, and \(L(f)\) is by definition the stated integral.
The private lemma `continuous_of_nu_bound` turns the seminorm bound into
continuity: on each level `CentralSchwartz.ofLevel K` the bound uses the
single defining seminorm \(\nu_r\) with constant \(M\int B\,d\nu\ge 0\),
so `WithSeminorms.continuous_normedSpace_rng` gives continuity there, and
`CentralSchwartz.continuous_iff_continuous_comp`, the universal property
of the inductive limit, gives continuity on the whole space.

**Compact lifts.** The private lemma `integral_on_lift` handles the
comparison. For \(F\in C_c(G,\mathbb C)\) the product \(Fa\) is continuous
with compact support, so the integral formula of the compatible triple
\((\mu,\mu_C,\nu)\) (`IsCompatible.integral_formula`) writes
\(\int_G Fa\,d\mu\) as the \(\nu\)-integral of the fibre averages. At a
representative \(g=s(q)\) the equivariance of \(a\) gives
\[
 \int_C F(zg)a(zg)\,d\mu_C(z)=\int_C F(zg)\zeta(z)\,d\mu_C(z)\,a(g)
   = P_\zeta F(g)\,a(g),
\]
where \(P_\zeta\) is `CentralLift.project μC ζ`. Substituting
\(P_\zeta F=f\) yields \(L(f)=\int_G F(g)a(g)\,d\mu(g)\).
