# From spectral counting to summable elliptic rows

`Langlands.TraceFormula.TwistedDiscrete.SpectralCounting D d C b` records a
weighted polynomial counting estimate. The spectral height $D$ is at least one,
the mass $d$ is nonnegative, and the mass of every finite set of indices of
height at most $R\ge1$ is bounded by $C R^b$, with $C\ge0$ and $b$ natural.
This includes multiplicity counts on blocks. `refine_blocks` passes to finer
indices when their mass over every finite part of a block is at most its
original mass. One can include an arbitrary family of inactive rows at mass zero.

## Summation

For every natural $k>b$, `sum_le`, `summable` and `tsum_le` give

$$
   \sum_i d_i D_i^{-k}\le 2^{b+1} C.
$$

The proof partitions any finite set into shells
$2^n\le D_i<2^{n+1}$. In a shell the counting bound gives mass at most
$C 2^{(n+1)b}$ and the inverse weight is at most $2^{-n(b+1)}$. The resulting
geometric bound is uniform over the finite sets, so it proves summability
even for an index type without a countability assumption.

## Elliptic comparison

The estimate is motivated by Müller and Wakatsuki, arXiv:2607.18870v3,
Theorem 11.1, pp. 14–16, in particular (11.1) and the treatment of (11.2).
The block height there is $1+\lambda_\pi^2+\lambda_\tau^2$ and the block
mass is a dimension of fixed vectors. Dropping the nonnegative frequency
term in (11.1) gives the lower bound $D\le4|z|^2$ for the elliptic scalar $z$.

Given Hilbert bases with a joint counting bound over labels and rows,
`rows` constructs `NormalizedDiscrete.SpectralRows` with weights
$4^k d_i/D_i^k$. Summability on the dependent sum gives summability within
and across labels. `rows_mass_le` bounds the iterated sum by
$4^k 2^{b+1} C$. For `rows_comparison`, either the original row vanishes,
or its mass is at least one and the auxiliary row is the original row
multiplied by $z^{2k}$ with the indicated lower bound. Taking norms gives
the comparison used by the frequency estimates. `rows_comparison_iterate`
proves the same result using a single differentiation rule valid on the test
space, by induction on the iteration order. The scalar can vary with the row
and frequency.

These are analytic implications. The polynomial counting estimate, the
choice of spectral bases, and the differentiated action and its lower bound
in a given automorphic realization are inputs.
