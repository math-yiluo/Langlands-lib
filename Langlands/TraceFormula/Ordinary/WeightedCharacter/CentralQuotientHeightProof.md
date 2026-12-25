# Proof of the descent of the minimal central height

`Langlands.TraceFormula.Ordinary.WeightedCharacter.centralQuotientHeight`
proves `CentralQuotientHeightStatement`. Write
$\tau(g)=\inf_{z\in C}\sigma(zg)$ for `centralInfHeight C σ g`. The private
lemmas of this file prove the separate assertions: `height_attained`,
`height_invariant`, `height_level`, `height_continuous` and
`height_fiber_lower`.

## Attainment, invariance and continuity

For fixed $g$ the set of $z\in C$ with $\sigma(zg)\le\sigma(g)$ is nonempty,
since it contains $1$. It is compact: it is the preimage of the compact
sublevel $\{\sigma\le\sigma(g)\}$ under right translation by $g$, which is a
homeomorphism, and the inclusion of the closed subgroup $C$ is a closed
embedding. The continuous function $z\mapsto\sigma(zg)$ has a minimum on
this set, and that minimum is a global minimum on $C$. So the infimum
$\tau(g)$ is attained (`height_attained`). It is nonnegative because every
value $\sigma(zg)$ is. Writing $g=z^{-1}(zg)$ for a minimizer $z$ gives the
inclusion of $\{\tau\le N\}$ in $C\cdot\{\sigma\le N\}$.

Reindexing the infimum by right translation $w\mapsto wz$ of $C$ proves
$\tau(zg)=\tau(g)$ for $z\in C$ (`height_invariant`). For $k,l\in K$ and
$z\in C$, centrality gives $z\,kgl=k(zg)l$, so the bi-invariance of $\sigma$
gives $\sigma(z\,kgl)=\sigma(zg)$ and hence $\tau(kgl)=\tau(g)$
(`height_level`). In particular $\tau$ is constant on each open coset $xK$,
so $\tau$ is locally constant and therefore continuous (`height_continuous`).

## The damped square on the quotient

Let $S=\{x\in C: x\in K\}$, an open subset of $C$ containing $1$, so
$\mu_C(S)>0$. Put
$$F(g)=\Xi(g)^2(1+\sigma(g))^{-s},\qquad B(q)=\Xi(g_q)^2(1+\tau(g_q))^{-s},$$
where $g_q$ is the representative `q.out` of $q\in C\backslash G$. Fix $g$
and a minimizer $z$ with $\sigma(zg)=\tau(g)$. For $x\in S$, the left
$C$-invariance of $\Xi$ and the left $K$-invariance of $\sigma$ give
$$F(xzg)=\Xi(g)^2(1+\sigma(zg))^{-s}=\Xi(g)^2(1+\tau(g))^{-s}.$$
Right invariance of $\mu_C$ replaces $x$ by $xz$ in the fibre integral, so
$$\Xi(g)^2(1+\tau(g))^{-s}\,\mu_C(S)\le\int_S F(xzg)\,d\mu_C(x)
\le\int_C F(xg)\,d\mu_C(x)$$
(`height_fiber_lower`). Apply this at $g=g_q$ and integrate over the
quotient. The Weil formula for nonnegative measurable functions,
`Langlands.HarishChandraSchwartz.lintegral_lintegral_out_eq`, identifies the
iterated integral with $\int_G F\,d\mu$, which is finite by hypothesis. Hence
$$\Bigl(\int_{C\backslash G}B\,d\nu\Bigr)\,\mu_C(S)<\infty,$$
and since $\mu_C(S)>0$ the integral of $B$ is finite. This uses that $C$, a
closed subgroup, is locally compact and second countable.

The function $g\mapsto\Xi(g)^2(1+\tau(g))^{-s}$ is continuous and left
$C$-invariant, so `Langlands.HarishChandraSchwartz.continuous_out_of_invariant`
shows that $B$ is continuous, in particular almost everywhere strongly
measurable. As $B\ge 0$, finiteness of $\int B\,d\nu$ is finiteness of its
integral of norms, and $B$ is integrable for $\nu$.
