# Norms of bounded intertwiners from a pointed irreducible representation

`Langlands.TraceFormula.TwistedDiscrete.IntertwinerNorm` proves
`Langlands.TraceFormula.TwistedDiscrete.norm_intertwiner_apply`.

Let $\rho$ be a norm-preserving representation of a group $G$ on a complex
Hilbert space $H$. Let `P : PointedIrreducible ρ` have unit vector
$w_0$ (`P.point`). For a bounded intertwiner $T$ from `P.space` to $H$ and
any $v$ in `P.space`, the theorem gives

$$
\|Tv\| = \|Tw_0\|\,\|v\|.
$$

The intertwining condition uses `L2Factorization.intertwiners` with target
`⊤` and the action `boundedAction ρ hρ`. By
[`inner_intertwiners`](../L2Factorization/MultiplicitySpace.md) applied to
$T$ twice at $v$, one has
$\langle Tv,Tv\rangle=\langle Tw_0,Tw_0\rangle\langle v,v\rangle$.
Taking norms gives equality of the squares of the two nonnegative quantities.
