# Rapid decay below an upper twisted parabolic

Let $U$ be a set of simple-root orbits and let $Q$ be a finite set of simple
roots. For the height $H=H_0(x)$ and parameter $p$, `Adelic.intervalKernel`
is the finite sum

$$
 \sum_I a(Q,I,U;H-p)\,K_I(x,x).
$$

Here $a$ is the signed [interval coefficient](IntervalCoefficient.md), and
$K_I$ is the adelic `kernel` for the parabolic determined by $I$, the
automorphism, character, test function and class set. This internal sum
collects the terms with a common ordinary root cutoff index before the
truncated Siegel indicator is applied. Its specialization to the full set of
orbits equals `relativeKernel` by `intervalKernel_top`.

For $L\ge0$, `fixedBand` consists of $v$ such that all orbit weights of
`fixedLevel` at $(U,v)$ have absolute value at most $L$.
The theorem `intervalDecay` bounds

$$
 \left|\sum_I a(Q,I,U;H-p)\,K_I(x,x)\right| H_\rho(x)^m
$$

for every natural $m$ on the norm-one part of the truncated Siegel set
for $Q,T_1,p$ with $H-p$ in this band. Here $\rho$ is a closed matrix
representation of positive size and $H_\rho$ is the adelic matrix height.
The bound is uniform in $Q,U$, in the character and in sets satisfying
the stated stability under right translation by the twisted rational radical
inside every relevant parabolic. The other data, including the compact
factors, the test function, the parameters and the width $L$, are fixed.

The proof uses [pairedDecay](RelativeDecayProof.md) with the complex casts of
the interval coefficients and the predicate of membership in `fixedBand`.
The coefficient bound is `norm_intervalCoefficient_le`. The lower bounds
on Levi roots and the opposite coefficients along a large orbit come from
`intervalPairing`. The analytic inputs are `siegelSupport`,
`kernelGrowthStatement` and `radicalDecay`. The estimate is pointwise
and precedes integration over the quotient.
