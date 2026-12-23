# Inserting a partition into a relative parabolic sum

The lemmas in this module prepare the expansion of the relative diagonal.
They combine the coset identities in `Global.ArthurTruncation` with
the projection identities of `TwistedParabolic.OrbitCones`.

## Nested sums

Let $L_j\le M\le N$ be subgroups of a common group with $j$ in a finite
set $S$. Let $g$ be left $M$-invariant and finitely supported on
$M\backslash N$. Suppose that the functions $f_j$ are left $L_j$-invariant
and that for each representative $c$ of $M\backslash N$ the finite sums
over $L_j\backslash M$ satisfy

$$
 \sum_{j\in S}\sum_d f_j(dc)=1.
$$

`tsum_nested_partition` gives finite support for each product $f_j g$ on
$L_j\backslash N$ and the identity

$$
 \sum_c g(c)=\sum_{j\in S}\sum_{e\in L_j\backslash N} f_j(e)g(e).
$$

The proof inserts the partition and interchanges the sums using the finite
support of $g$. Then `tsum_nestedCosets` collapses the two coset sums and
gives the stated finiteness.

## Finiteness of a relative piece

Write $H$ for the adelic height and $L_U$ for `fixedLevel`. For
$a\in P_U(F)$, `Adelic.fixedLevel_mul` gives
$L_U(H(ax)-p)=L_U(H(x)-p)$ by `project_mul` and `fixedLevel_congr`.
The same invariance holds for membership in `fixedBand`.

Fix $x$, $I$, $U$ and $p$. By `ProjectionProof.project_surjective`, choose
$q$ whose orbit weights outside $I$ are those of $L_U(H(x)-p)$ minus one.
If the relative piece is nonzero at $ax$ for $a\in P_U(F)$, its dual
coefficient is nonzero. By `dual_weight_le` and the invariance just proved,
all orbit weights outside $I$ at $H(ax)-p$ are at least their values at
$L_U(H(x)-p)$. Thus the full strict cutoff for $I$ at $H(ax)-(p+q)$ equals
one. It is invariant on left $P_I(F)$-cosets. The embedding of nested cosets
into the full rational coset space and `cutoffBounds` on the singleton
$\{x\}$ now give `Adelic.finite_relativePiece`. This argument only needs a
shift for one base point at a time.
