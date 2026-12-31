# The truncated central kernel on Cartan Schwartz pairs

Write $G=\mathrm{SL}_2(F)$ over a locally compact nontrivially normed
ultrametric field, with Haar measure $dg$, and fix a uniformizer.
For two tests in `GroupSchwartz` with the same central character,
`integrable_kernel_and_diagonal` proves absolute convergence of the
central kernel at every pair of arguments and of its truncated diagonal
at every real cutoff. The measure on $G/Z(G)$ is the pushforward of $dg$.

`cutoffMeasure` is the product of $dg$ with its restriction to the
Cartan cutoff. `truncatedKernel_eq_integral` identifies the central
truncation with the integral of
$f_1(x)\overline{f_2(y^{-1}xy)}$ against this measure.
`continuous_truncatedKernel` proves joint continuity in both tests for
each fixed cutoff. The estimate here need not be uniform in the cutoff.

## Proof

Suppose the preimages of each Cartan ball $B_n$ under two measurable
maps $x,y$ have measure at most $A\,dg(B_n)$ for one finite $A$.
Write $s_n=|\pi^{-n}|_F$. By `measure_cartanBall_le` the volume of
$B_n$ is at most $(2n+1)dg(B_0)s_n^2$. In the intersection for indices
$n,m$, use the marginal whose $s$ is smaller. This bounds the joint mass
by $2A\,dg(B_0)(n+m+1)s_ns_m$. The resulting integrable majorant
uses radial decay of order three by `integrable_radialDecay`.
`norm_tensor_sub_le` and `ContinuousDensity.of_majorant` then give
joint continuity in $L^1$.

Left and right translation preserve Haar measure, so this applies to
the kernel integrand on $G$. Taking both translates trivial and both
tests equal also gives `memLp_two`. The central characters cancel, which
allows passage to the quotient by `integrable_onQuotient_map_iff`.
For $(x,y)\mapsto x$ and $(x,y)\mapsto y^{-1}xy$, use $dg$ in the first
coordinate and any finite measure in the second. Invariance of $dg$
under conjugation gives both marginal bounds with the total mass of
the second measure. Restricting to the compact cutoff and applying
`integrable_kernel_diagonal_map`, `truncatedKernel_map` and Fubini gives
the stated convergence and integral identities.
