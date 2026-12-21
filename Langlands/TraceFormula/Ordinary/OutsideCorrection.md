# Vanishing of the correction for reciprocal rank-one ratios

J. Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
§3, pp. 43–44, compares (3.7) with the fixed-parabolic family in
(3.10). In the proof of Lemma 3.2 he uses the functional equation of
the global normalizing factors to obtain vanishing of the correction
$\nu_M^L$ for $L\ne M$. The following direct proof works once the
normalized shift ratios have a reciprocal rank-one factorization.

## Model for the global factors

Fix a chamber $P$. For each $\alpha\in P$, use the real coordinate
$t=\Lambda(\operatorname{pr}_a\alpha)$, with the imaginary unit and
any fixed rescaling absorbed into $f_\alpha(t)$. Write $f=f_\alpha$
for the normalized ratio in the direction positive in $P$. Assume
$f(0)=1$ and real differentiability at zero. Take the opposite ratio
at the same shift to be $f(t)^{-1}$. The functions below are products
of the indicated factors over $\alpha\in P$.

| Family at chamber $S$ | $\alpha\in S$ | $\alpha\notin S$ |
| --- | --- | --- |
| `fixedShift` | $1$ | $f(t)^{-1}$ |
| `halfShift` | $f(t/2)$ | $f(t/2)^{-1}$ |
| `correction` | $f(t/2)$ | $f(t)/f(t/2)$ |

Since the finitely many denominators are nonzero near zero,
`halfShift_eq` identifies the second family with the product of
the first and third there. The formulas encode reciprocity. Their
application to automorphic representations requires the factorization
and functional equation of the global normalizing factors.

## Proof of the face limits

First `unit_limits` treats the constant family. For a regular point of
$L$, the reciprocal theta sum has a limit by smooth extension on the
face. Its denominators are homogeneous of the same degree $n$ by the
chamber basis of the relative space for the roots of $L$. Doubling
the parameter therefore multiplies the sum by $2^{-n}$. When
$\mathfrak a_L\ne a$, the relative space has positive dimension, so
the limit is zero. When $\mathfrak a_L=a$ the face is a chamber and
the sum equals one.

For each root, the two branches in the last row agree at zero and
have derivative $f'(0)/2$ there. Thus `correction_slope` gives

$$g(t)=\frac{f(t)/f(t/2)-f(t/2)}{t}\longrightarrow 0.$$

Off the walls the root factor is $f(t/2)+g(t)B_S(\Lambda)$, where
$B_S$ equals $0$ on chambers containing $\alpha$ and $t$ on all
others. The family $B$ is smooth and satisfies the wall condition.
Indeed, a change of membership of $\alpha$ across a wall forces the
restricted root to be parallel to the wall normal.

Induct on the number of factors, proving that multiplication by
their product preserves each face limit of every smooth family $b$.
For one more factor apply the induction hypothesis to both $b$ and
$bB$. Both have finite face limits by smooth extension. The first
limit is multiplied by one and the second by zero. Applying this
argument to the constant family proves `correction_limits` through
the full off-wall filter.

Finally `recursion_of_halfShift` applies `recursion` to this
comparison. It assumes the local and outside product agrees with
`halfShift` as a germ, the local value at $M$ is one, and the
outside, local and fixed-parabolic families have the indicated
Levi-dependent limits.
