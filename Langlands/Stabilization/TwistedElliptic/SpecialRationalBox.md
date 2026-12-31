# Rational box ratios via the image of the rational stabilizer

This internal reduction combines `SpecialKernelReduction` with the
algebraic comparison of `SpecialProjectionComparison`. Write $J$ for the
rational image of $P.I$ in $Q.H$. It is geometrically conjugate to $Q.I$,
with inner Galois discrepancy. The quotient $P.I\to J$ and the projection
of the two inner groups have the same central kernel torus $K$.

## The geometric input

`SpecialProjectionProductBoxesStatement` asks for two transport tests $t,v$,
compact outside neighborhoods and an `ImageTest` from $Q.I$ to $J$. This last
test uses the same representation of $Q.H$ on both sides, the rational
boxes of $v$ on the first side and new image boxes on the second. The
outside equivalence must be induced at each place by a conjugation over
the tensor product of the algebraic closure and the completion. The
conjugating point may depend on the place. The product of local trace ratios from $Q.I$ to $J$
must be the factor of $t$ divided by the factor of $v$.

For all sufficiently small positive radii, both projections must have the
`FiberBox` property with the same slice $W$ in $K(\mathbb A)$. For the
projection of inner groups the boxes are the inner boxes of $t$ and $v$.
For the projection to $J$ the boxes are the preimages of the rational
box of $t$ and the image box under the two adelic inclusions. The slice is
a neighborhood of the identity with compact closure. The input includes
measurability of the relevant boxes. It involves no Haar measure choices.

## Computing the image ratio

Apply `ConnectedTraceProductStatement` with $Q.I$ as reference group.
The inner discrepancy gives the same character module for $J$. The
uniqueness theorem `connected_existsUnique_isCovolume` identifies the two
product measures with the prescribed connected measures at their
respective covolumes.

At each place outside the exceptional set, naturality of the common
matrix representation gives a conjugation of
the two matrices over that algebra. The trace comparison then yields
one-place mass ratios tending to one. Haar uniqueness in
`image_mass_of_ratio_one` gives exact preservation of the slice measures.
The two unit limits now give scale one for the outside map. On the
exceptional set the chart densities give the required ratios by
`TraceMeasureAt.ratio`. Multiplying these limits by the outside factor
proves `ImageTest.limit`. In terms of the masses $D'$ for $Q.I$ and $D_J$
for $J$, this says that $D'/D_J$ tends to the product of local ratios.

## Using both central projections

`connectedFiberAverage_of_central` combines the central Tamagawa integral
identity with the existence of measurable averages. The scheme kernel
identity gives exactness on adelic points at the middle group. Thus
`FiberBox.measure_eq` on $P.I\to J$ computes the rational source mass as
$D=wD_J$, with $w$ the mass of $W$. The neighborhood and compact closure
conditions ensure $0<w<\infty$. Cancel $w$ in the ratio $wD'/D$ to obtain
the preceding limit. On the projection of inner models `FiberBox.fiberTest`
gives the same $w$ as fiber mass. These facts prove the rational box input
of `SpecialKernelReduction`.

`specialEnlargementProjection_of_product` combines these reductions with
common enlargement existence, the comparison of rational images and the
inner transport reduction. The conclusion is conditional on the listed
geometric, connected measure and local transport hypotheses.
