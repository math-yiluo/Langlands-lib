# Dimensions and carrier sums on polytopal face charts

`Langlands.Topology.Polyhedral.Atlas` combines the finite geometry of
`Polyhedral.AffineEquiv` and the chart model of `CellularSheaf.Polytopal`.
The declarations below are in `Langlands.Topology.CellularSheaf`.

## One chart for each carrier fibre

Let `A : SubdivisionAtlas P Q` have old face poset $P$ and fine face poset
$Q$. Each chart over $p$ is a genuine finite polyhedral refinement. Its old
faces are indexed by $\{r\mid r\le p\}$ and its fine faces by `A.patch p`.
The patch consists exactly of the $q$ with $c(q)\le p$ for the global
carrier $c$. These are the atlas hypotheses and consequences used here.
Neither poset has to be finite. In particular one can use compatible finite
closed-face charts of a locally finite complex.

`SubdivisionAtlas.topFace` takes $p$ back through the chart's old index
isomorphism. It dominates every old face there (`le_topFace`). `coarseDim`
uses its geometric dimension. `fineDim` measures $q$ in the chart of $c(q)$,
where $q$ always occurs. Thus every term of the sum over `A.fibre p`, the
finite set of $q$ carried by $p$, uses the same chart (`fineDim_eq`). This
choice needs no comparison between different ambient coordinate spaces.

`chart_fibre` identifies the fine faces carried by the chart's top face
with the global fibre, using `carrier_chart`. The fine index is injective.
Every $q$ with $c(q)=p$ belongs to the patch, so the index reaches all of
that fibre. The resulting bijection proves `sum_fibre` for any weight
$w\colon\mathbb N\to M$ in an additive commutative monoid. Writing $c_p$
for the finite chart carrier and $F_p$ for its top old face gives

$$
\sum_{q\, :\, c(q)=p} w(\operatorname{fineDim}(q))
= \sum_{C\, :\, c_p(C)=F_p} w(\dim C).
$$

With $w(n)=(-1)^n$ in the integers, `euler_of_chart` takes the finite
`Refines.Balanced` identity for that chart and deduces the global fibre sum
$(-1)^{\operatorname{coarseDim}(p)}$. This is a transfer of the finite
formula, with no sum over all old faces.

## Comparison with the finite geometry

For `SubdivisionAtlas.ofRefines h` the two dimensions reduce to the original
geometric ones and `ofRefines_fibre` recovers the filter by the finite
carrier. Thus `ofRefines_sum` equates a finite weighted sum over $F$ to the
sum over the top old cell after restricting the actual complexes to the
closed set underlying $F$.

`polyhedralMapIso` uses `Complex.mapFace` as the face bijection in
`affineIso`. The closed sets are direct images by definition. This gives an
isomorphism of cellular spaces from the original finite complex to its
transport along any real affine equivalence.
