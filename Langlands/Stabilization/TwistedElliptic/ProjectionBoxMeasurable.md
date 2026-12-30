# Measurability of shrinking adelic chart boxes

The product formula for projection boxes needs measurable sets in the ambient
group. This module derives that property from compactness away from the
exceptional places and the local coordinates already used to compare densities.

For `Chart.eventually_isSigmaCompact`, take radii below the chart radius.
The tube based at the singleton identity is the continuous image of an open
ball in a finite power of the field. Over a proper field the ball is locally
compact and second countable, hence σ-compact. Its image is σ-compact as well.
`LocalRatio.eventually_isSigmaCompact` applies this argument to both charts.
`RatioAt.eventually_isSigmaCompact` uses the properness of each archimedean
and finite completion supplied by `ChartField`.

`boxParam` multiplies an element of the outside set by the values of a family
indexed by the finite set of places, in the list order used by `box`. The
extension by the identity off the index set has no effect on the product.
Restricting an arbitrary family to that set gives the reverse inclusion in
`range_boxParam`. Each factor in the product varies continuously. When the
outside set is compact and each indexed set is σ-compact, the parameter
space and the range are σ-compact. In a Hausdorff group with measurable open
sets the compact pieces of the range are closed and measurable. This proves
`measurableSet_box`.
