# Absolute convergence over the elliptic locus

For $G=\mathrm{SL}_2(F)$ over a locally compact nontrivially normed ultrametric
field, write $B_T$ for the Cartan ball of radius $R=e^{|T|}$, and $K$ for the
integral subgroup. The internal set `cutoffPairs` consists of $(x,y)$ with
$x,y^{-1}xy\in B_T$ and $y$ in a specified set. The measure is the product of
Haar measure restricted to the elliptic locus in the first variable and full
Haar measure in the second. `measure_cutoffPairs_lt_top` proves finite measure
when the second variable is unrestricted. Since both cutoffs are indicators,
this proves `integrable_elliptic_cutoff`.

Choose a uniformizer $\pi$ and $m\ge0$ such that $R^2\le\|\pi\|^{-m}$.
The conjugating variable $y$ belongs either to the ball of radius
$\|\pi\|^{-(m+2)}$ or to a shell indexed by $n\ge0$, with radius in

$$
 (\|\pi\|^{-(m+2(n+1))},\ \|\pi\|^{-N}],\qquad N=m+2(n+2).
$$

The initial ball gives finite measure by compactness. For the shell, put
$\varepsilon=\|\pi\|^{n+1}$. Then $R^2\le\varepsilon^2 r(y)$ where $r$ is
the Cartan radius. By `ellipticBox_section` an integral conjugation depending
on $y$ carries the whole elliptic section in $x$ into the corresponding box.
Haar measure is invariant under this conjugation. Tonelli's theorem therefore
bounds the shell contribution by the box volume times the volume of the ball
at level $N$. No measurable choice of conjugating matrices is needed.

By `SLTwoEllipticBoxVolume` and `SLTwoCartanGrowth` the two scaling factors
in this product multiply to
$|\pi^{4(n+1)}|_F |\pi^{-2N}|_F=|\pi^{-2(m+2)}|_F$.
The remaining bound is $dg(B_T)dg(K)$ times this constant times
$(2N+1)\,2\cdot 2^{-n}$. The latter sequence is summable, proving finiteness.

`cartanBoundsFamily` combines this result with `integrable_splitBallDensity`
of `SLTwoSplitBound`. Thus the two estimates of `SLTwoCartanBounds` hold
unconditionally in the specified family. Applying the reduction there proves
`convergence_of_uniqueConstantTerm` with `UniqueConstantTermStatement` in
universes zero as the sole extra hypothesis. That hypothesis enters when
identifying the selected constant weight with one minus the volume weight.
