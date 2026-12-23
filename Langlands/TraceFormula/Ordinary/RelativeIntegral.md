# Integrating one spectral summand in stages

Arthur, *A stable trace formula I. General expansions and asymptotic
formulae*, §3, pp. 47–49, passes from (3.14) to (3.15) by integrating
first in the variable of the intermediate Levi. This module derives the
change of variables and the absolute bound for one summand.

Fix $M\le K\le N$ and a spherical global discrete label $\sigma$ of $M$.
Write $T_A^B$ for the relative twists, $q:T_M^N\to T_M^K$ for
restriction and $b(\xi)$ for `D.term h σ ξ`, the product of the
discrete coefficient and the outside factor for $M\le K$.
`fullTerm` is $b(q\eta)j(\eta)$ on $T_M^N$, with $j$ the function
of the full parameter that plays the role of the normalized trace.

Under `HeightPairing`, restriction acts by orthogonal projection
in parameter coordinates. On the product of the two orthogonal spaces,
`estimate_project` applies `AnalyticEstimate.project_mul` to the outside
factor and the constant one. The two spaces span the full relative space
by surjectivity of `RelativeAxes.join` and intersect trivially by
orthogonality. Thus the pullback of the outside factor has integrable
absolute value after division by a power of $1+\|\eta\|$.
`integrable_fullTerm` deduces absolute integrability if $j$ is strongly
measurable and $\|j(\eta)\|(1+\|\eta\|)^n$ is bounded for each natural
$n$, using parameter coordinates for the norm. These hypotheses on $j$
are inputs.

Assume `HeightPairing` and `NormalizedAxes`. For any integrable
`fullTerm`, Fubini and `measurePreserving_join` give
$$
 \int_{T_M^N} b(q\eta)j(\eta)\,d\eta
 = \int_{T_M^K} b(\xi)\left(\int_{T_K^N}
     j(\operatorname{join}(\xi,\psi))\,d\psi\right)d\xi.
$$
`integrable_fibre` proves integrability of the outer integrand.
`integral_norm_fibre_le` bounds the integral of its norm by the integral
of the norm of `fullTerm` by applying the triangle inequality inside
Fubini. This bound requires no separate cancellation estimate on $b$.
