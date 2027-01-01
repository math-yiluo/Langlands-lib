# The normalized corner of a good local model

`TraceDensity.moments_of_model` takes the two local algebra properties in
`SphericalCharacterBound`. It constructs `HasSphericalMoments` on the rational
points of a split simply connected group with nontrivial points over a
nonarchimedean local field, given an integral model with connected reductive
special fibre.

The integral points form a compact open subgroup $K$ by
`isCompact_integralPoints_localField` and `isOpen_integralPoints_localField`.
The Haar measure attached to this positive compact set has $\mu(K)=1$.
`rationalReductiveUnimodularity` with `standardCocharacter` makes the modular
character trivial. The measure is therefore right invariant and, being regular,
invariant under inversion. Apply `cornerLaurentMoments` using
`hyperspecialCornerCommutativity` and both local algebra hypotheses, all for
this same subgroup and measure.

`TraceDensity.HasSphericalMoments.comap` proves invariance under transport
along a topological group isomorphism $d:G\to H$. Pull the subgroup back and
push Haar measure along the inverse map. Then $d$ preserves measure, so the
new subgroup still has mass one. `cornerCoordinateEquiv` pulls the function
back along $d$, preserves the norm integral and intertwines star and
multiplication. The equivalence preserves powers including the zeroth and
$d(1)=1$, so the sequence of identity values is unchanged.
