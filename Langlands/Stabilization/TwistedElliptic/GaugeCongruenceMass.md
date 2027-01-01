# The normalized mass from congruence indices

Let $M$ be a smooth affine model over a Henselian local domain with nonzero principal maximal ideal and finite residue field $k$ of size $q$. If the Lie dimension of the generic group is $d$, the model Lie module has a basis of size $d$ and the special fibre has Lie dimension $d$. Indeed, choose a basis of the finite free Lie module and transport it using the [generic](../../GroupScheme/IntegralModel/LieLattice.md) and [special](../../GroupScheme/IntegralModel/LieLatticeReduction.md) base-change isomorphisms. Comparison with the given generic dimension determines its cardinality.

Suppose the integral subgroup is represented injectively as a compact subgroup of a topological group with left invariant measure, and at all sufficiently large levels the corresponding congruence subgroups are open. Write $m$ for its mass and $j_n$ for the mass at level $n+1$. The [relative index formula](../../GroupScheme/IntegralModel/CongruenceIndex.md) and translation invariance give

$$m=(q^d)^n\,\#M_k(k)\,j_n.$$

For the reference mass $u$ and small additive volumes $v_n$, assume $u=(q^d)^{n+1}v_n$, as in the [additive ball calculation](GaugeAdditiveBalls.md). Hence $m/u$ is eventually $(j_n/v_n)\,\#M_k(k)/q^d$. If the small-volume ratios tend to one, uniqueness of the limit gives the exact mass formula. The only cancellation needed in this algebra is of positive powers of $q$.
