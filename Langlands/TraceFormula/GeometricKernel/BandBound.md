# Absolute periodization on a band of upper fixed heights

`Adelic.bandDiagonal` restricts the [relative diagonal](RelativeDiagonal.md)
for the upper twisted index $U$ to points $x$ with $H_0(x)-p$ in
`fixedBand` of width $L$. It is zero elsewhere. This auxiliary restriction
allows the uniform bounds from [interval decay](IntervalDecay.md) to be
used in the ordinary partition.

For a sufficiently positive $p$, `bandBound` gives a finite bound on

$$
 \sum_{r\in P_U(F)\backslash G(F)}
 \left|\operatorname{bandDiagonal}_U(rx)\right|
$$

uniform in $U$ and in the norm-one adelic point $x$. The width $L\ge0$
and the test function are fixed. The theorem assumes a based action
transporting the root data, the fixed-pair condition, compatible compact
and covering data, the relative Siegel partition, stability of the class
set under the twisted rational radical in each parabolic and rational
parabolic invariance of the kernel diagonals. The sum uses extended
nonnegative real norms.

## Proof

Apply `intervalExpansion` and insert the band restriction into each
ordinary summand using `fixedBand_mul`. Only $Q\subseteq\Delta_U$
contributes. Each restricted summand is left $P_Q(F)$-invariant.
By the triangle inequality, the absolute periodization is bounded by
the sum over $Q$ of nonnegative double sums over the cosets of $P_U(F)$
in $G(F)$ and of $P_Q(F)$ in $P_U(F)$. `nested_enorm_sum` uses the
coset tower equivalence to identify each double sum with one sum over
$P_Q(F)\backslash G(F)$. The representative changes preserve the
summand by invariance.

Choose a positive-size closed matrix representation and take the decay
order supplied by [cosetBound_enorm](BoundednessProof.md). For every
nonzero term the Siegel indicator supplies a representative in the
truncated Siegel set. It remains in the norm-one group and the band.
At that representative the summand equals `intervalKernel`, so
`intervalDecay` gives the required weighted estimate. The absolute
coset bound and a finite sum over $Q$ give the result.
