# From common projections to independence of the homogeneous measure

`enlargementProjectionReduction` proves
[`EnlargementProjectionReductionStatement`](EnlargementProjectionReduction.md).
Assume `ConnectedTamagawaStatement`, `AdelicTransportStatement` and
`CommonProjectionStatement`. Let \(P,P'\) be connected enlargements of
possibly different resolutions of the same stable centralizer at a
quasi-semisimple rational point. Suppose \(P\) computes the topology and
Borel measure \(dx\) on the adelic cosets. Choose the common enlargement
\(Q\) with `Q.Projects P` and `Q.Projects P'`.

## An open cover and a second measure

Use `adelicComparison` to identify the cosets with the fixed geometric
classes in \(Q\). For each coset \(c\), choose a representative of its
class. It is invariant by the definition of `AdelicPair.Fixed`. Thus
\(c\) lies at the identity in the orbit chart of some \(x\in Q.\mathrm{Rep}\).

`AdelicPair.Projects.open_orbitMap` factors each such chart through a
chart in \(P\). If \(p\) is the given projection at \(x\) and \(z\) its
target representative, the first map is
\[
 \operatorname{Stab}_Q(x)\backslash H_Q(\mathbb A_F)
   \longrightarrow \operatorname{Stab}_P(z)\backslash H_P(\mathbb A_F),
 \qquad [g]\longmapsto [p(g)].
\]
This is an open embedding by `OpenProjection.isOpenEmbedding_chart`.
Composing with the measured chart of \(z\) gives the chart of \(x\),
by the equivalence of presentations on every group element.

The topology in \(dx\) is second countable by
`regular_invariant_of_measures` and `isClosed_stab`. Thus the images
of the charts of \(Q\) have a countable subcover.
`AdelicPair.Projects.countable_cover` projects its representatives to
\(P'\). Every point of each selected chart is presented in the orbit of
the corresponding representative in \(P'\). This gives the cover needed
by `exists_measures`. Apply that theorem using `adelicComparison` for
\(P'\), the connected Tamagawa measure of its ambient group, closed
stabilizers and a transported family to obtain \(dx'\) computed by \(P'\).

## Comparing the measures

`AdelicPair.Projects.eq_of_measures` first compares the two topologies.
All the charts of \(Q\) are open embeddings in both, so the topologies
agree by `OrbitGluing.topology_eq_of_isOpenEmbedding`. After substituting
this equality, both measures have the same Borel domain.

Take a connected Tamagawa measure on \(H_Q(\mathbb A_F)\) and a transported
family in \(Q\). At each \(c\) take \(x\) as above. The two target charts
agree on the projected classes of all \(g\in H_Q(\mathbb A_F)\) since
both presentations are equivalent to the one by \(xg\).
`MatchedMeasureCharts.of_projections` applies to the identity equivalence
at \(c\). Its two `SameKernel` hypotheses use the same ambient and
stabilizer measures in \(Q\). Cancelling each projection's kernel in its
two Weil integrals therefore gives equal masses for the two images of
every Borel subset of the common chart.

`MatchedMeasureCharts.measurePreserving` passes from these local comparisons
to the full measures by second countability. The identity pushes \(dx\)
forward to itself, so the measures agree. This identifies \(dx'\) with
\(dx\) as an entire `CosetMeasure` and transfers `P'.Measures` to \(dx\).
