# Joint absolute bound for the two split terms

Let $F$ be a nonarchimedean locally compact field, $G=\mathrm{SL}_2(F)$,
$M$ the diagonal torus, and $Q=G/M$. For $\ell>0$, `splitWeight` is

$$
|D(\gamma)|_F\bigl(1+v_\ell(u_1,u_2)\bigr),
\qquad (\gamma,u_1,u_2)\in M\times Q\times Q,
$$

where the field modulus is `haarScale` and $v_\ell$ is the orbital volume
weight with Lebesgue measure scaled by $\ell^{-1}$. `splitMass dt dq ℓ`
uses this density against $dt\,dq\,dq$. As in `splitBallDensity`, the sum
of weights controls the unweighted and volume-weighted geometric integrals
before division by the Weyl order.

Take Haar measure $dg$ and diagonal Haar measure $dt$ giving the units mass one.
Use `sliceMeasure` for $dq$ on the height-zero slice of `heightSlice`.
For a uniformizer $\pi$, `Uniformizer.splitPairs n m` restricts the two
conjugates $u_i\gamma u_i^{-1}$ to Cartan balls $B_n,B_m$, respectively.
`Uniformizer.splitMass_bound` gives a finite constant $C$ independent of $n,m$
such that

$$
\mathrm{splitMass}(\mathrm{splitPairs}(n,m))
\le C(n+m+1)^2 |\pi^{-n}|_F |\pi^{-m}|_F.
$$

The proof applies the support and width estimates in `SLTwoSplitBound`
separately to the two variables. Put $e=\gamma_{00}-\gamma_{11}$ and
$s=-\log\|\pi\|$. If $e=0$ the discriminant vanishes. Otherwise the first
quotient width is at most $\log\|\pi^{-n}/e\|$ and the second at most
$\log\|\pi^{-m}/e\|$. By `sliceMeasure_width_volume` the corresponding
balls contribute a product of volumes
$dg(K)^2|\pi^{-n}/e|_F|\pi^{-m}/e|_F$. The factor $|D(\gamma)|_F=|e|_F^2$
cancels both denominators.

The sum of weights is bounded on the support by
$1+\ell^{-1}(n+m)s+2\ell^{-1}\max(0,-\log\|e\|)$.
The first two terms need only be integrated on the diagonal cutoff of
height at most $ns$ in absolute value. Its mass is $2n+1$ by
`measure_height_segment`. The last term uses `gapPenalty`, the negative
part of the logarithm, with the Lean convention $\log 0=0$.
It vanishes off the units by ultrametricity. Its integral is finite by
`integrableOn_log_eigenGap` on the compact diagonal cutoff at zero.
Together these estimates give the quadratic factor.
