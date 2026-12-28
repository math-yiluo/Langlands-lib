# Independence of the general-position coefficient

The measure-space description after (3.12) in Arthur, *A stable trace
formula. I. General expansions*, §3, pp. 45–46, allows exceptional
twists to be removed. For the affine parameter model,
`AffineParameters.ae_coefficient` proves that two choices of domains in
general position give the same coefficient almost everywhere for the
spectral measure (3.11). The hypotheses are normalized axes, radial
affine parameters for each choice and measurable twist lists. The two
systems of affine parameters can even take values in different spaces.

The map `OutsideData.transition` conjugates a linear isometry between
the relative parameter spaces by the coordinate maps on the two twist
axes. It preserves their measures because the coordinates transport
those measures to Euclidean volume. For fixed charts, there is at most
one such linear isometry identifying them, by injectivity of the second
chart. There are countably many charts when one includes all the
discrete classes. Thus almost every twist is carried into a prescribed
collection of conull sets by every matching transition.

By `AffineInduction`, each retained occurrence of the representation
at a general twist gives such a transition. `ae_retained` concludes
that almost everywhere along a branch, every occurrence retained by the
first choice survives the second. Applying this argument in both
directions gives equality of the restricted rows and hence of their
sums. Measurability of the two coefficients lets this equality pass
through the pushforwards and sums defining (3.11).

This compares two general-position restrictions. It leaves open the
comparison with a transpose retaining arbitrary exceptional occurrences.
