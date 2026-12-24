# Absolute convergence after central projection

Arthur, *A stable trace formula I*, §3, pp. 47–49, writes (3.14) as a
series of integrals over the full relative axis of each inducing Levi
and splits the global weighted character. Here is a sufficient estimate
for absolute convergence at this stage, derived from the hypotheses of
`IntertwiningComparison`.

For a spherical inducing class $\sigma$ of $M\le N$, the `majorant` sums
the integrals of the absolute values of the individual splitting terms
over all intermediate $K$. Each integral uses the whole axis for $M\le N$
and includes the discrete coefficient. The terms outside $[M,N]$ vanish.
`DerivativeBounds.integrable` gives integrability on the interval.
The almost everywhere splitting, the triangle inequality and finite
additivity of the integral give `spherical_bound`.

For fixed $K$ the majorant summand is summable over $\sigma$. In the
finite support case, vanishing of the action on the test forces every
weighted pairing to vanish. Otherwise `DerivativeBounds.integral_norm_le`
provides a summable bound by hypothesis. Summing over the finite set of
Levis gives `summable_majorant`.

Ramified classes have zero action almost everywhere. Extending from the
spherical classes by this observation proves `integrable_globalTerm` and
`absolute_globalTerm` on the complete support selected by the central
character. The estimates concern one fixed radius and do not address
convergence on the complementary central characters.
