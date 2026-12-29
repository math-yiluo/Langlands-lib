# The split Cartan ball estimate

`integrable_splitBallDensity` proves the split estimate in `CartanBounds`
for every positive weight scale $\ell$. The setting is a nontrivially normed,
locally compact ultrametric field $F$, an arbitrary group Haar measure $dg$ on
$G=\mathrm{SL}_2(F)$, and a Haar measure $dt$ on the diagonal torus $M$ for
which the units have mass one. The quotient measure $dq$ is the height slice
measure of `SLTwoSlice`.

Let $K$ denote the integral subgroup. Given a cutoff $T$, choose $a$ in the
field with $\|a\|\ge e^{|T|}$. For $\gamma=\operatorname{diag}(t,t^{-1})$,
put $d=t-t^{-1}$. The bound in `splitBallDensity_bound` for the integral of
the absolute density over the two quotient variables is

$$
 \mathbf 1_{A_T}(\gamma)\,(dg(K)|a|_F)^2
 \left(1+\frac{2}{\ell}\big|\log\|a\|-\log\|d\|\big|\right).
$$

Here `diagonalCutoff` $A_T$ is the intersection of the group cutoff with
$M$, and `logGapFactor` is the parenthesized expression with the logarithm
extended by zero. These are internal majorants derived as follows.

* If a conjugate of $\gamma$ lies in the cutoff, so does $\gamma$.
  When the eigenvalue norms differ, their maximum equals the norm of the
  trace, bounded by the radius of the conjugate. Otherwise both norms are one.
  Also $A_T$ is compact since the diagonal subgroup is closed.
* A nonzero density requires $d\ne0$. By `gap_mul_exp_width_le` each quotient
  width is at most $\log\|a/d\|$, so $\|a/d\|\ge1$. The volume weight is the
  sum of the widths divided by $\ell$. Adding one gives the stated factor
  as an upper bound.
* By `sliceMeasure_width_volume` the two quotient coordinates range over a
  set of product measure at most $(dg(K)|a/d|_F)^2$. The Weyl discriminant is
  $-d^2$. Multiplicativity of the additive Haar scaling factor cancels the
  denominator exactly, as proved in `discriminant_cancel`. A zero density
  contributes nothing, including at the singular parameters.
* `integrableOn_log_eigenGap` of `SLTwoGapLog` gives integrability of the
  majorant on the torus. Product measurability and the integrability criterion
  for product measures now give the result.

This proves the split half of `CartanBounds` independently of the elliptic
estimate and of uniqueness of the truncation constant.
