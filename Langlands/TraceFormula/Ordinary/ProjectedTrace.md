# Projection of a weighted trace to a central character

Arthur, *A stable trace formula I. General expansions*, §3, pp. 39–40,
passes from (3.5) to (3.6) by integrating central translates of a lift.
The following is a version for a finite weighted family of commuting
unitary terms on a group $H$. In the norm-one setting $H$ plays the role
of $G(\mathbb A)^1$, $Z$ of $Z(\mathbb A)^1$, and $\Gamma$ of $Z(F)$.

Given a selection $s$, `TraceFamily.projected` is the integral

$$
 \int_{\Gamma\backslash Z} J_s(f_z)\zeta(z)\,d\nu(z),
 \qquad f_z(x)=f(zx),
$$

where $J_s$ is the weighted sum of compressed traces. The proof assumes
that $Z$ is central, $\Gamma$ acts trivially in every ambient action,
$\zeta$ is continuous and trivial on $\Gamma$, and $\nu$ is a right
invariant probability on the quotient. The measure on $H$ is left
invariant and finite on compact sets. `Estimated` supplies the scalar
approximation and dimension bounds for the continuous compactly supported
lift $f$.

Each contributing class occurs in some term. Consequently its continuous
central character $\chi_\pi$ is trivial on $\Gamma$. The same estimates
apply to every $f_z$, and `trace_translate` expands the translated trace
with factors $\chi_\pi(z)^{-1}$. By `CentralProjection.average_eq_tsum`
we can integrate the absolutely convergent series and use orthogonality.
`projected_expansion` proves integrability and gives the absolutely
convergent sum

$$
 \sum_{\pi\in s,\ b(\pi)\ne0,\ \chi_\pi=\zeta}
 b(\pi)\operatorname{tr}\pi(f).
$$

`projected_expansion_all` includes zero coefficients. The probability
normalization leaves the collected coefficients unchanged.

For right invariant central measure and compatible quotient measure on
$Z\backslash H$, `projected_eq_of_project_eq` proves equality of the
two integrals for any two lifts satisfying the estimates and having equal
`CentralLift.project`. Indeed the integrated irreducible operators agree
on the retained classes by the quotient integral formula. Uniqueness of
the sum then gives the claimed equality. The argument does not require
an a priori expansion or a choice of central characters as data.
