# Intertwining comparison in a common section realization

Arthur, *A Stable Trace Formula I*, §3, pp. 47–49, passes from the
centrally projected sum (3.14) to unramified labels and splits the global
weight. This module gives the part of the comparison that follows from
using the same section realization before and after projection.

`SectionFamily.OutsidePicture` uses the compact picture condition of
`FixedSections` with the actual inclusions of the outside levels of
$M\le N$. Assume this condition at a discrete label with the specified
central character and at a relative twist. `ramified` proves that the
integrated operator on a level test is zero if that label is ramified
outside the test places. Indeed, any nonzero image vector would be fixed
by the outside compact of $N$ by `SectionFamily.fixed`. Compactness and
`inducing_fixed` would give a nonzero vector fixed by the outside compact
of $M$, contradicting ramification.

`LocalWeights` places the normalized local weights on the selected
Hilbert spaces of the global family. `intertwining` uses the integrated
action on the lifted tests. In `comparison` the identity isometry therefore
intertwines both actions and both global weights. Almost everywhere validity
of the compact picture condition suffices to remove the ramified terms.
The norm inequality for the integral gives summability of the unrestricted
contributions from summability of the integrals of their norms.

The result is a `RadiusComparison` usable with `RadiusComparison.project`
and `RadiusComparison.expansion`. The unrestricted formula at translated
lifts, the stated summability, the compact picture condition and the
splitting of weights are inputs. So are the height and measure
normalizations, derivative bounds, finite support or summable bounds,
local fibre identities, countability, regularity and measurability used by
`IntertwiningComparison`. The norm inequality alone supplies no proof of
integrability along the unrestricted axes.
