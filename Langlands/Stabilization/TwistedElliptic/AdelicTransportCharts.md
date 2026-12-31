# From simultaneous trace charts to slice measures

At a place $p$, `AdelicPair.TransportCharts` asks for parameter maps
on two one-place groups, the stabilizer of a representative $x$ and the
ordinary image of $A$. It asks for a single tangent comparison matrix
over a nontrivial algebra over the completion. The same data must yield
`HasCommonCharts` for each closed matrix representation of $H$ evaluated
at $p$. The norm, local exponent and interpretation of the ratio are
those of [InnerLocalCharts](InnerLocalCharts.md).

`exists_sliceComparison_of_charts` turns these data into one family of
Haar measures for all representatives and places. The ordinary image
equals the stabilizer at the identity, so it is closed. Choose Haar
measures on its one-place subgroups once. For each $x,p$, start from
one closed matrix representation of $H$. The simultaneous calibration
of [TraceDensityReference](TraceDensityReference.md) supplies a Haar
measure on the corresponding stabilizer slice, compatible with the
chosen reference measure for every closed matrix representation.

For a pair $x,y$ and any such representation, cancel the common
reference measure at $p$. This gives a nondegenerate chart pair and
the required limit for every chart pair realizing `RatioAt`. These
are the two clauses of `SliceComparison` from
[TraceDensitySliceComparison](TraceDensitySliceComparison.md).
