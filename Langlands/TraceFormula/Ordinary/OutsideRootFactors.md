# First derivatives and the face limits of normalizing products

J. Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
§3, pp. 42–44, uses the limit (3.8) of the normalizing family
(3.7) and its analogues for the Levi subgroups in the splitting
formula. This module derives a finite expression for these limits
when the chamber functions are products of normalized rank-one
ratios at a regular spectral parameter.

## Factors

Let $T$ be a finite subset of the roots $R$ with nonzero restriction
to $a=\mathfrak a_M$. For $\alpha\in T$ let
$t_\alpha=\Lambda(\operatorname{pr}_a\alpha)$. At a chamber $S$ use
the factor $f_\alpha(t_\alpha)$ if $\alpha\in S$ and
$g_\alpha(t_\alpha)$ otherwise. `rootProduct` multiplies these
factors. In this convention the sign and the size of any shift,
including the half shift in (3.7), are incorporated in the functions.
`Normalized` requires both functions to take the value one at zero
and be real differentiable there. They can be unrelated away from
zero. Identifying the automorphic ratios with such a product at the
regular parameters requires separate factorization and regularity
results.

## Chamber formula

Put $B_\alpha(S,\Lambda)=0$ if $\alpha\in S$ and $t_\alpha$
otherwise. Off the walls the factor at $\alpha$ equals

$$f_\alpha(t_\alpha)+
  \frac{g_\alpha(t_\alpha)-f_\alpha(t_\alpha)}{t_\alpha}
  B_\alpha(S,\Lambda).$$

For $J\subseteq T$ the product $B_J$ over $J$ is the smooth family
`wallProduct`. The wall condition holds because crossing a wall can
only change the sign of a root whose restricted vector lies along
the wall normal. Such a vector evaluates to zero on the wall.
Smooth extension therefore gives a finite limit $b_J$ for
`cM R a (wallProduct a J)` through the off-wall filter, by taking
the face at zero. Expanding the product before summing over chambers
and taking limits term by term gives `derivativeSum`,

$$\sum_{J\subseteq T}
 \left(\prod_{\alpha\in J}(g'_\alpha(0)-f'_\alpha(0))\right)b_J.$$

`rootProduct_limit` proves convergence to this value and
`coefficient_rootProduct` identifies it with `coefficient`.

## Restriction to a face

For a regular point of a Levi space $L$, the roots of the face form
`subsystem R L`, the roots with zero restriction to $L$. In the
chambers above that face the other roots have constant signs. Their
product comes out of the chamber sum and tends to one. For the
remaining roots the chamber sum is exactly the full sum for the
subsystem. Approaching zero off the walls of $R$ also avoids the
subsystem walls. This proves `rootProduct_limits`, with the same
derivative formula applied to the subsystem and the active part of
$T$. In particular `rootLimits_self` gives one at $M$, and
`rootLimits_centralSpace` gives the full coefficient at $G$.
