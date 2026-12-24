# Regrouping traces by visible isotypic parts

Let $\rho$ be a complex isometric representation of a group $G$, and let $K$
be any subgroup. For a set $S$ of isotypic parts write $H_S$ for the closed
span `SelectedTrace.space S`. The condition `VisiblePartition K S A` requires
that the blocks $A_i$ be pairwise disjoint subsets of $S$ and cover every
$E\in S$ with $E^K\ne 0$. A part with $E^K=0$ can be omitted or included in
one block. This is the abstract coverage condition suggested by the selection
of ordinary discrete classes at a Hecke level in `HeckeDiscrete.Covers`.

On a Hilbert space, suppose a bounded operator $B$ has range in the $K$-fixed
vectors and its compression $B_S$ to $H_S$ is trace class. Write $B_{A_i}$ for
the corresponding compression to $H_{A_i}$. Then `VisiblePartition.traceClass`
gives trace class on every block and `VisiblePartition.hasSum` proves the
unconditional sum

$$
\sum_i \operatorname{tr}(B_{A_i})=\operatorname{tr}(B_S).
$$

The assumptions concern the range of $B$ and the trace class of $B_S$. They
allow $B$ to move vectors between distinct isotypic parts.

## Proof

`traceClass_of_le` compresses inside a closed subspace and identifies the
result with the ambient compression by `compression_traceClass_of_comap`.
This applies to each block because inclusion of sets of isotypic parts gives
inclusion of their closed spans.

Orthogonal projection onto a closed invariant subspace $V$ commutes with the
action. The compression to $V$ therefore has range in $V^K$. The lemma
`compression_trace_of_range` and the same identification of nested compressions
show that the trace on $V$ equals the fixed trace on $V^K$.

The isotypic parts are pairwise orthogonal. Applying
`hasSum_trace_summandCompression_of_closure_iSup` and the fixed trace identity
gives `hasSum_fixed` on $S$ and separately on each block. Map the disjoint
union of the blocks into $S$ by forgetting the index. Disjointness makes the
map injective. Outside its image the fixed space is zero by coverage, so the
fixed trace vanishes. `Function.Injective.hasSum_iff` reindexes the sum by this
disjoint union, and `HasSum.sigma` regroups the resulting terms by block.
