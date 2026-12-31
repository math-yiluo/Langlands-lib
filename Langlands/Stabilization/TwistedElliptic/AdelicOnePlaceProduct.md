# Haar factorization at one place

Let $S$ be a closed adelic subgroup defined place by place, and fix a place
$p$. Its elements supported at $p$ and its elements trivial at $p$ form
commuting subgroups. A product of one element of each determines both
factors, by evaluation at every place. The map `splitAt` is the resulting
topological group isomorphism onto $S$. Its inverse inserts the value at
$p$ and divides the original point by this insertion.

`IsPlacewise.onePlaceProduct` prescribes a Haar measure on the factor away
from $p$. Pulling a Haar measure on $S$ through the isomorphism and applying
Haar uniqueness gives a scalar multiple of a product measure. Absorb that
positive scalar into the measure supported at $p$. The resulting
`OnePlaceProduct` records the equality of ambient measures and the
measurable embedding used for the product. `onePlaceProduct_top` applies
this construction to the full adelic group.

These facts give an iterated integral formula and the mass of a chart tube.
For two such groups with a common outside factor and measure, thicken each
local ball by the same compact identity neighborhood in that factor. Its
mass is finite and positive, hence cancels from the volume ratio. In
`OnePlaceProduct.calibrated`, this first gives the local ratio for the charts
witnessing `Agrees`. The change of charts theorem `Chart.Calibrated.change`
gives the same calibration for any pair of charts with nonsingular Gram
matrices in the given multiplicative matrix representation.
