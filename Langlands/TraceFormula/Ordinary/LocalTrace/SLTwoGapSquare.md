# Square integrability near a repeated eigenvalue

Let the diagonal torus of SL₂ over a locally compact nontrivially normed
ultrametric field carry a locally finite left invariant measure giving the
unit subgroup mass one. Write $a$ for the first diagonal entry and $s>0$ for
the height step attached to the chosen uniformizer. `Uniformizer.orbitalExcess`
is the part of `orbitalLoss` above one, namely
$$
 E(t)=\max\{0,-\log\|a-a^{-1}\|/s\}.
$$
We use Lean's value $\log 0=0$. This auxiliary function isolates the possible
singularity in the orbital estimate of `SLTwoOrbitalDecay`.

`memLp_log_diagonal` strengthens the annulus argument of `SLTwoGapLog`.
Around any $c$ of norm one, the annulus of distances between $\|b\|^{n+2}$
and $\|b\|^{n+1}$ for a uniformizer $b$ has mass at most $2^{-n}$ by
`measureReal_diagonalBall_le`. The squared logarithm is bounded there by
$(n+2)^2(\log\|b\|)^2$. The product is summable. The integrand vanishes
at the center, and continuity handles the rest of any compact set.

`memLp_log_eigenGap` uses $(a-a^{-1})a=(a-1)(a+1)$ away from zeros.
The two logarithms with centers $1,-1$ belong locally to $L^2$, and the
height $\log\|a\|$ is continuous. At a zero of the gap, the absolute
logarithm is bounded by the absolute value of the same sum by its zero
convention. For $\|a\|\ne1$ the ultrametric equality gives gap norm greater
than one. Thus $E$ vanishes outside the compact unit subgroup. On that
subgroup the absolute gap logarithm divided by $s$ dominates $E$.
`integrable_orbitalLoss_sub_one` concludes that $E$ belongs globally to
both $L^2$ and $L^1$, using the finite measure of its support for the latter.
