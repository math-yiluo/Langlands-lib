# A common exponential weight on reverse rays

For a fixed positive direction in rank one, `exists_eigenrow_radialL2Bound`
provides a single real $d_0$ such that for every intercept and every represented
eigenrow, almost every boundary point has both
$$
  p(t)\in L^2([0,\infty)),\qquad e^{-d_0t}p(-t)\in L^2([0,\infty)).
$$
Here $p$ is `rankOneBoundaryProfile`. The exceptional set may depend on the
intercept and eigenrow. The direction determines the slope $b$ by evaluation
of the fundamental weight.

The proof combines `RankOneForwardIntegral` and `EigenrowHeightGrowth`.
Choose a positive-size closed matrix embedding and a common degree $r$ for
the constant terms. Write $H$ for the matrix height, $z(s,y)$ for the
boundary point and $a_0(s)$ for its split factor. The chart comes from a
multiplicative equivalence with the additive coordinates, giving
$z(s+u,y)=a_0(s)z(u,y)$. The exponential density formula gives
$\delta(s+u)=\delta(s)\delta(u)$.

For $q(t)=a-bt$, the continuous majorant
$w(t)=\sqrt{\delta(q(t))}H(z(q(t),y))^r$ satisfies $w(t+1)\le B w(t)$
by submultiplicativity of the height. The factor
$$
  B=\sqrt{\delta(-b)}H(a_0(-b))^r
$$
is `rankOneGrowthFactor`. A bound on the unit interval and induction using
$B\le e^B$ give $w(t)\le C e^{Bt}$ for $t\ge 0$. This proves
`reverse_bound_rankOneSplitProfile` after including the leading constant
of the polynomial estimate. Only the leading constant depends on the row,
intercept and boundary point. Taking $d_0=B+1$ in `HasRadialL2Bound.of_growth`
gives the two estimates together.
