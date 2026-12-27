# Siegel expansion of a family of parabolic kernels

For a family $L_I$ of two-variable complex kernels indexed by standard
twisted parabolics, `familyDiagonal` is the signed sum

$$
\sum_I(-1)^{e(I)}\sum_{\delta\in P_I(F)\backslash G(F)}
\widehat\tau_I(H(\delta x)-p)L_I(\delta x,\delta x).
$$

The implementation uses `modifiedDiagonal`. In `familyRelative` the
coefficient of $(-1)^{e(I)}L_I(y,y)$ is `relativeCoefficient` for a
lower ordinary parabolic $Q$, evaluated at $H(y)-p$.

`familyDiagonal_descent` assumes joint continuity of each kernel and
invariance of its diagonal under the rational parabolic and the canonical
split centre. It gives measurability and boundedness on compact sets
upstairs, invariance under the product of the rational group and the
split centre, and a measurable function on the canonical quotient
whose pullback is the given sum. The proof supplies `diagonalDescent`
with the bounds, invariances and local finiteness from `cutoffBounds`.

`familyExpansion` assumes just rational parabolic invariance of the
diagonal entries, a Siegel covering and a relative Siegel partition.
For all sufficiently deep $p$, uniformly in the family, the result is a
sum over ordinary $Q$ and $Q(F)\backslash G(F)$ of the Siegel indicator
times `familyRelative`. The summand is $Q(F)$-invariant and the coset
sum has finite support at each $x$.

This is an internal generalization of the regrouping in `ExpansionProof`.
For each $I$, restrict the partition to the lower parabolics contained
in $P_I$ and apply `parabolicDiagonal_eq_relativeSum`. Finiteness of the
cutoff support at $x$ gives finiteness of each regrouped term. Extending
by zero to all ordinary $Q$ allows the two finite index sums to be
interchanged. The finite support on the coset space then permits moving
the sum over $I$ inside the coset sum.
