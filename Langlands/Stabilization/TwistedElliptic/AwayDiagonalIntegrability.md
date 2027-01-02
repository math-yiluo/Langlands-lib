# Integrability after inserting a local test

`GaugeLevel.integrable_awayDiagonal` extends the analytic condition of
`GaugeLevel.IsAwayFactor` to an arbitrary Schwartz–Bruhat function $b$
on the selected locally compact totally disconnected Hausdorff group $L$.
It gives pointwise summability of the real rational diagonal and
integrability of its remainder on the fundamental domain $D$.

Choose a compact open subgroup $K$ fixing $b$ on the right by
`Hecke.TestFunction.commonCompactOpenBiInvariance`. The image $S$ of the
topological support in $L/K$ is compact and discrete, hence finite.
With representatives $r_q$ of these cosets we have

$$ b(l)=\sum_{q\in S} b(r_q) 1_K(r_q^{-1}l). $$

Only the coset of $l$ can contribute. If this coset is missing from $S$,
the value of $b$ on it vanishes.

Write $f_b(g)=w(g)b(p(g))$ and put $u=1_K$. Since $p j$ is the identity
and $w$ is invariant under left multiplication by $j(L)$, the same
expansion writes $f_b$ as a linear combination of left translates of
$f_u$. Both functions are continuous with compact support by the
away-factor hypotheses.

Use the pushforward gauge measure $m$. As in `TamagawaKernelReductionProof`,
semisimplicity identifies the real mass of $D$ with the positive level
mass, giving finiteness for $m|_D$. Unimodularity and separability allow
`Analysis.exists_domain_action` to realize the kernels on $L^2(D,m)$
by integrating an isometric action $\pi$. Denote these operators by $T_b$.
Integrating the finite expansion gives

$$ T_b=\left(\sum_{q\in S} b(r_q)\pi(j(r_q))\right)\circ T_u. $$

Indeed on each vector the integrands are integrable by the isometric
bound. Left invariance of $m$ changes variables in each summand, and the
bounded map $\pi(j(r_q))$ commutes with integration. The indicator clause
of `IsAwayFactor` makes $T_u$ trace class. The ideal property gives the
same conclusion for $T_b$. Now `real_diagonal_of_kernel` gives the
pointwise sum and its integrability. Subtracting the identity term
preserves integrability because the domain has finite measure.
