# Kernel integrability and truncation asymptotics on SL₂

`localTruncation` proves [SLTwoLocalTruncationStatement](SLTwoTruncationStatement.md)
by applying `localTruncation_of_weyl` to [convergence](SLTwoConvergence.md)
and [ordinaryWeylFamily](SLTwoWeylMeasure.md).

Let $G=\mathrm{SL}_2(F)$ and $Z$ be its centre. The only measure supplied
is Haar measure $dg$ on $G$. Both kernel integrals use its image on $G/Z$.
The two locally constant, compactly supported tests transform by the same
inverse central character, so the character factors cancel in the product
with the conjugate second test. `integrable_kernel_and_diagonal` gives
absolute convergence of the kernel for all $x,y$ and of the truncated
diagonal for every real cutoff $T$.

For the asymptotic, [SLTwoAsymptotic](SLTwoAsymptotic.md) chooses a positive
generator of the height lattice and uses `exists_normalized_weil` to obtain
normalized diagonal Haar measure and a compatible quotient measure.
`integrable_densities_of_convergence` gives σ-finiteness of the quotient
measure and absolute integrability of the elliptic and split densities,
including the volume-weighted split density. The Weyl formula then
identifies the truncated kernel at each lattice point with the sum of
the elliptic term at that cutoff and half the split term at that cutoff.

`asymptotic_of_weyl` combines the elliptic limit and the affine split
asymptotic at $\delta=1$. By `regionFilter_le_one` the same approximation
works for every $\delta>0$. When $\delta>2$, only $T=0$ satisfies
$\delta|T|\le 2T$, so the limit condition is vacuous. The conclusion here
is existence of a constant term.
