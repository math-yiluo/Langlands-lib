# Central character projection of an absolutely convergent distribution

Arthur, *A stable trace formula I. General expansions*, §3, pp. 39–40,
passes from (3.5) to (3.6) by integrating the translated distribution
against $\zeta$ on $Z(F)\backslash Z(\mathbb A)^1$. This module isolates
the analytic step. The group `Z` represents $Z(\mathbb A)^1$, the subgroup
`Γ` represents the rational points, and `ν` is a right invariant probability
measure on the left quotient. This normalization preserves the coefficient
of each surviving term.

`average Γ ν ζ J` integrates $J(z)\zeta(z)$ using one representative of
each coset. `out_mk` proves independence of this choice for characters
trivial on `Γ`, and `continuous_out` proves continuity on the quotient
for continuous characters. In particular, if

$$
J(z)=\sum_i \chi_i(z)^{-1} a_i
$$

with all characters trivial on `Γ`, the integrand is constant on each
coset. The inverse appears because the translation of a test is
$f_z(x)=f(zx)$.

`orthogonality` computes the average of $\chi^{-1}$. For $\chi=\zeta$
the integrand is one. Otherwise right translation by a point where the
characters differ multiplies the integral by a scalar distinct from one
while leaving its value unchanged. This argument also works with the
Bochner integral convention on functions that are not integrable.

`average_eq_tsum` assumes the displayed expansion, continuity of the
characters and $\sum_i |a_i|<\infty$. It proves both integrability of
the weighted function on the quotient and the identity

$$
\operatorname{average}(J)=\sum_{i\, :\, \chi_i=\zeta} a_i .
$$

The proof restricts to the countable support of the coefficients. Each
summand has constant absolute value $|a_i|$, so its integral norm is
$|a_i|$. The summable integral norms justify integrability and interchange
of sum and integral. Orthogonality then gives the indicated subseries,
and zeros may be restored on the full index type. Application to (3.5)
requires the spectral expansion and its absolute convergence separately.
