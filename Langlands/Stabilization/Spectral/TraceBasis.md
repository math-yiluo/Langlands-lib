# Changing basis for locally finite sums of traces

Mœglin–Waldspurger, vol. II, X.5.4, pp. 1210–1211, compare three bases
at fixed $(\nu,c^V)$. The passage from an algebraic basis to a possibly
infinite formal combination needs a finiteness argument. `ChangeStatement`
is a sufficient criterion for this passage, with the local representation
theory separated from the linear algebra.

Let $U(t,f)$ mean that the test $f$ has allowed compact types $t$. A basis
index is visible at $t$ if its trace is nonzero on some such test.
`FiniteAtTypes` is finiteness of the visible part of the support for every
$t$. For a partition $p$ of the basis indices, `Blocks` requires each $t$
to see finitely many blocks and each block to be covered by finitely many
visibility sets. In particular one may use a Bernstein decomposition with
these two properties. The second requirement is uniform over all elements
of a block.

An algebraic change of basis $M$ is an isomorphism of finitely supported
coefficient spaces. `Represents` expresses each source trace in the new
basis using the column $M e_i$. Each output block must receive terms from
only finitely many input blocks, for both $M$ and its inverse. This holds
for changes preserving a common partition. The formulation allows distinct
partitions on the two sides.

Under these assumptions finiteness at each type is equivalent to finiteness
of the support in each block. The formula
$$
 (\operatorname{change}_M a)_j=\sum_i a_i(M e_i)_j
$$
has only finitely many nonzero terms at each $j$. It preserves finiteness at
each type, has inverse given by the same formula for $M^{-1}$, and preserves
the trace on every test lying in some $U(t,\cdot)$. The statement also gives
these conclusions starting in the other basis. No absolute convergence
across different spectral labels is asserted. Existence and the indicated
block properties of the particular bases are separate inputs.
