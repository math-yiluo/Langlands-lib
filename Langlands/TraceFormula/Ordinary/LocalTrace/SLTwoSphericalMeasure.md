# Spherical function and small entries on integral SL₂

Use the upper Borel and its character `upperModulus` from `SLTwoIwasawa`
over a locally compact nontrivially normed ultrametric field $F$.
`spherical` specializes `HarishChandraSchwartz.xi` to this data and
$K=\mathrm{SL}_2(\mathcal O_F)$ with probability Haar measure. The
Iwasawa decomposition, openness of $K$ and triviality of the character on
the intersection give positivity and continuity by the general results
in `HarishChandraSchwartz.Spherical`.

For a uniformizer $\pi$, `cartanWeight_le_spherical` proves
$|\pi^n|_F\leq\Xi(g)$ for $n$ the Cartan level of $g$. Indeed the bottom
row norm of $kg$ is at most the Cartan radius of $g$, hence at most
$\|\pi^n\|^{-1}$. The formula `upperWeight_eq` and monotonicity of the
normalized absolute value give the bound before integration.

`smallEntry_le` proves, for $\|c\|\leq 1$ and $k$ distributed according
to probability Haar on $K$,

$$\Pr(\|k_{10}\|\leq\|c\|)\leq |c|_F.$$

The unit-radius case follows from total mass one. For smaller radii,
the determinant forces both diagonal entries to have norm one.
Normalize group Haar to give $K$ mass one and identify its restriction
with the pushforward of the probability on $K$ using
`Langlands.Analysis.restrict_eq_smul_map_normalizedHaar`. The matrices
in the event belong to the pivot box with unit pivot, upper entry bounded
by one and lower entry bounded by $\|c\|$. The result follows from
`measure_pivotBox_le` with torus units of mass one, using
`exists_normalized_weil` to choose the torus measure.
