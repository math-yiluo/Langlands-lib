# Gluing a topology and a measure along orbit charts

This module is pure topology and measure theory. It contains the gluing
step used to put a topology and a measure on a set that is a disjoint union
of orbits, each orbit being identified with a known locally compact measure
space. The module `Langlands.Stabilization.TwistedElliptic.HomogeneousMeasureCharts`
applies it to the adelic cosets of a stable centralizer, where the orbits are
those of the adelic points of a connected enlargement.

## Setting

A set \(X\) receives maps \(E_x : Y_x \to X\) indexed by \(x\in\iota\). Each
\(Y_x\) is a topological space with a measurable structure and a measure
\(\nu_x\). The following two definitions allow arbitrary measurable structures.

- `Transitions E ν` says that whenever \(E_x(a) = E_y(b)\), there is a
  homeomorphism \(L : Y_y \to Y_x\) with \(E_y = E_x\circ L\) that carries
  \(\nu_y\) to \(\nu_x\). So two charts that meet in one point have the same
  image and differ by a measure-preserving homeomorphism of their domains
  (`Transitions.range_eq`, `Transitions.range_eq_or_disjoint`).
- `IsGlued E ν μ`, for a topology and a measure \(\mu\) on \(X\), says that
  every \(E_x\) is an open embedding and that
  \(\nu_x(s) = \mu(E_x(s))\) for every measurable \(s\subseteq Y_x\).

For the measure results below, equip each \(Y_x\) with its Borel σ-algebra
and \(X\) with the Borel σ-algebra of the topology under consideration.
An open embedding then takes Borel sets to Borel sets, and the preimage of
any Borel set under it is Borel. These facts let us apply the defining
measure identity both to chart images and to preimages of sets in \(X\).

## Existence

`gluedTopology E` is the final topology of the charts, the supremum of the
coinduced topologies. `isOpenEmbedding_gluedTopology` shows that for injective
charts with transitions every \(E_x\) is an open embedding in it. The image of
an open \(U\subseteq Y_x\) pulls back under \(E_y\) to \(L^{-1}(U)\) when the
two images meet and to the empty set otherwise.

`exists_isGlued` assumes that every chart is injective, that `Transitions E ν`
holds and that the images of charts indexed by a countable
\(S\subseteq\iota\) cover \(X\). Given the Borel measures \(\nu_x\), it
constructs the topology above and a measure on its Borel sets satisfying
`IsGlued`. To build the measure, choose one chart
for each of the countably many distinct images \(E_x(Y_x)\), \(x\in S\), and
take the sum of the push-forwards \((E_x)_*\nu_x\) of the chosen charts. The
images are pairwise disjoint, and the transitions make the result independent
of the chart chosen for each image. So the sum restricts to \(\nu_x\) on every
chart.

## Uniqueness

For any cover by open embeddings, a set is open exactly when all its
preimages are open (`isOpen_iff_forall_isOpen_preimage`). Thus at most one
topology makes all the covering charts open embeddings
(`topology_eq_of_isOpenEmbedding`).

Fix this topology and use the Borel σ-algebras on \(X\) and every \(Y_x\).
Suppose `Transitions E ν` holds and the charts admit a countable subcover.
For `IsGlued E ν μ` and a Borel set \(B\), `IsGlued.measure_image_preimage`
gives
\[
  \mu(B\cap E_x(Y_x)) = \nu_x(E_x^{-1}(B)).
\]
By the transitions, the distinct images in the subcover are disjoint.
Summing the identity over one representative per image gives \(\mu(B)\).
If `IsGlued E ν' μ'` holds for the same charts and
\(\nu_x(E_x^{-1}(B))=\nu'_x(E_x^{-1}(B'))\) for every \(x\) and a Borel
set \(B'\), the sums agree. This proves \(\mu(B)=\mu'(B')\)
(`IsGlued.measure_eq_measure_of_preimage`). Taking the same glued measure
on both sides gives `IsGlued.measure_eq_of_preimage`. Taking \(\nu'=\nu\)
and \(B'=B\) for every Borel \(B\) proves uniqueness (`IsGlued.measure_eq`).

## Inherited properties

Assume `IsGlued E ν μ`, `Transitions E ν` and a countable subcover.
Continue to use the Borel σ-algebras on the chart domains and on \(X\)
for the measure results.

- `IsGlued.isClosed_range` proves each image is closed, since its complement is the
  union of the images disjoint from it, which are open.
- `IsGlued.t2Space` gives a Hausdorff \(X\) if every \(Y_x\) is Hausdorff. Two points in one
  image are separated inside that open image, and two points in different
  images are separated by the images themselves.
- `IsGlued.locallyCompactSpace` and `IsGlued.secondCountableTopology` pass
  local compactness and second countability from the charts to \(X\).
  The latter uses countability of the subcover.
- `IsGlued.isOpenPosMeasure` shows that \(\mu\) is positive on nonempty
  open sets if every \(\nu_x\) is.
- `IsGlued.isFiniteMeasureOnCompacts` assumes each \(Y_x\) is Hausdorff
  and each \(\nu_x\) is finite on compact sets. Finitely many open images
  cover a compact set \(K\). Its trace on each image is compact because
  the image is closed. The preimage \(E_x^{-1}(K)\) is therefore compact,
  hence closed in the Hausdorff chart and Borel there. Applying `IsGlued`
  to this preimage shows that each trace has finite measure, so \(\mu(K)\)
  is finite. This argument uses only the chart Borel structures and works
  even for an arbitrary measurable structure on \(X\).
- `IsGlued.regular` uses Hausdorff, locally compact, second countable charts
  whose measures are finite on compact sets. Then \(X\) is a locally compact second
  countable Hausdorff space. The measure \(\mu\) is finite on its compact sets,
  so it is regular by Mathlib's regularity of such measures.
- `IsGlued.continuous_measurePreserving` shows that a map \(T : X\to X\) given
  in every chart by a measure-preserving homeomorphism \(R_x\) of \(Y_x\), with
  \(T\circ E_x = E_x\circ R_x\), is continuous and preserves \(\mu\).
  For continuity, \(T^{-1}(U)\) is the union of the images
  \(E_x(R_x^{-1}(E_x^{-1}(U)))\), which are open. Measure preservation follows
  from `IsGlued.measure_eq_of_preimage` applied to a Borel set \(B\) and
  its Borel preimage \(T^{-1}(B)\). In each chart the set \(E_x^{-1}(B)\)
  is Borel, so \(R_x^{-1}(E_x^{-1}(B)) = E_x^{-1}(T^{-1}(B))\) has the
  same \(\nu_x\)-measure as \(E_x^{-1}(B)\).
