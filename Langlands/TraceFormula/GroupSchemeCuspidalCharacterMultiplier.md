# Unitary character multiplication on the full cuspidal space

Consider the canonical positive rational quotient for a connected reductive
group scheme over a number field, with the split torus and centrality data of
`fullAEL2CuspidalSubmodule`. Let \(\omega\) be a continuous circle-valued
character of the adelic group, trivial on the positive rational subgroup and on
the adelic points of each proper rational parabolic's unipotent radical.
`groupSchemeCuspidalCharacterMultiplier` is the restriction of
`positiveQuotientCharacterMultiplier` to the full cuspidal submodule.

Both multiplication by \(\omega\) and its inverse preserve the full cuspidal
submodule. For each canonical constant term at \(g\), the integrand at \(ng\)
acquires the scalar \(\omega(ng)=\omega(g)\). This preserves almost-everywhere
absolute convergence and vanishing of the separate constant terms.
`mem_aeParabolicCuspidalFunctionSubmodule_congr` transfers these properties to
the square-integrable representatives of the two operators.

`GroupSchemeCuspidalCharacterMultiplierCovarianceStatement` asserts that
\(\pi(g)M f=\omega(g)M\pi(g)f\) for the restricted right action \(\pi\).
The proof applies `quotientCharacterMultiplier_covariance` on the ambient
space. In the intertwiner convention this is
\(M\pi(g)f=\omega(g)^{-1}\pi(g)M f\).

The constant-term calculation gives the invariance under the determinant
weight used in the cuspidal trace comparison of Henniart–Herb, *Automorphic
induction for GL(n) (over local non-archimedean fields)*, §8.10.
