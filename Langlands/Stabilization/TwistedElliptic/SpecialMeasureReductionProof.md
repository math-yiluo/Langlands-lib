# From group measures to the special-space Tamagawa measure

`specialMeasureReduction` proves `SpecialMeasureReductionStatement`. The
conclusion is the full `SpecialMeasureStatement`, conditional on the inputs
listed in `SpecialMeasureReduction`. This is a derived argument using the
inner action, the Weil formula for left cosets and uniqueness of transport.
The extra hypotheses concern cochains, projections of groups, densities and
rational coordinates. The proof constructs the comparisons of measured
spaces from these data.

## A countable family of orbit charts

Write \(U_\sigma\) for the constant point attached to \(D.u(\sigma)\).
The discrepancy of \(x\) is \(c_x(\sigma)=xU_\sigma\sigma(x)^{-1}\).
In `cochain_discrepancy` its defect is the conjugate by \(x\) of the
prescribed defect, hence equals that defect by centrality. Local constancy
follows from local constancy of the original cochain and of the Galois
action on a fixed wide point. Admissibility gives the range condition.

If \(c_y(\sigma)=i c_x(\sigma)\sigma(i)^{-1}\) for a single \(i\) in the
wide subgroup, then \(z=x^{-1}i^{-1}y\) satisfies
\(\sigma(z)=U_\sigma^{-1}zU_\sigma\). The inner isomorphism induces a
bijection on wide points. Pulling \(z\) back through it gives a fixed
point by `action_wide`. Affine descent (`exists_extend_of_fixed`) gives
an adelic element \(g\) of the inner group. Thus \(y\) and `Y.acts x g`
give the same left coset. This proves `acts_of_cochainClass`.

`countable_cover` chooses one admissible representative of each realized
class, a countable set by `SpecialDiscrepancyCountStatement`. No choice
of a representative of an unrealized class is needed, even if the space
is empty. For each inner model, `exists_of_cochain_count` takes the
connected Tamagawa measure on its ambient group. Uniqueness up to a
scalar transfers right invariance from adelic Haar measure. Closedness
of the stabilizers and existence of their measures come from special
transport. `IsTransport.map_conjugate` supplies covariance, so
`Inner.exists_measures` glues the compatible orbit measures. Regularity
follows from `Inner.regular_of_measures`.

## Comparison and uniqueness

At \(a\) and its image under the set equivalence, choose representatives
and read the actual quotient measures and open embeddings from the two
measured orbits. `SpecialEnlargementProjectionStatement` supplies a common
group and subgroup with measures and two open projections. For each
projection the same kernel measure occurs in the ambient and subgroup
Weil formulas. `MatchedMeasureCharts.of_projections` cancels those
kernel measures and uses the intertwining on the common group to match
the two open charts. The identity gives the required point of the first
chart. This argument only needs open pieces of the orbits.

`compare_of_tamagawa` applies `MatchedMeasureCharts.homeomorph` and
`MatchedMeasureCharts.measurePreserving` to these local matches, using
second countability from regularity. It retains the section graph and
endpoint compatibility of the set equivalence. Two comparisons with
the same graph and target have equal underlying functions. Hence their
induced source topologies agree. With the Borel structures identified,
injectivity of pushforward under a measurable embedding gives equality
of the measures. Applying this argument with the identifying element
\(1\) proves uniqueness. In particular, constructing the volume in any
other inner model gives the same volume, so it satisfies the orbit
normalization in every model.

## The base subgroup and the point test

`IsTransport.at_base` extracts the covolumes and connected orders for
the two connected Tamagawa normalizations, together with the trace
density data and the product test from transport.
`InnerTamagawaDensityStatement` then identifies the pushforward of the
stabilizer measure with the pushforward of the rational subgroup measure.

`MeasuredOrbit.point_mass` checks this normalization separately. For
the identity inclusion as base identification the stabilizer is the full
group and the pushed measure is the ambient measure. By
`IsCompatible.full_mass_one_iff` the compatible quotient has total mass
one. Every element represents the identity coset and the orbit embedding
sends it to the given base point. The measured-orbit formula on the
whole quotient therefore assigns mass one to that singleton in the
special space.

## Rational comparison

`SpecialRationalFrameStatement` gives a frame in a torus resolution.
The frame equations identify the ordinary stabilizer with the special
stabilizer at the lift, and turn the ordinary conjugacy relation into
equality of the corresponding special cosets. Applying the section
formula at \(1\) in an ordinary measured fibre and using the rational
bijection from `SpecialSpaceStatement` proves admissibility of each lift.

`Realizes.transport` chooses special transports at all these lifts and
copies them across the subgroup equalities. The resulting family
satisfies ordinary transport. Its base condition is `IsTransport.at_base`.
For conjugacy, covariance and uniqueness of special transport identify
the conjugated measure, and `TraceDensity.map_conjugate_val` computes its
ambient pushforward. `SpecialOnePlaceDensityStatement` gives the remaining
local test. Ordinary transport uniqueness identifies the family with
the one used by the ordinary measure.

Finally, uniqueness of the connected Tamagawa measure identifies the
ambient measures. Equality of subgroup pushforwards gives equality of
the measures themselves since inclusion of a closed subgroup is a
measurable embedding. `IsCompatible.unique` now identifies the two
quotient measures. The frame's section formula identifies the orbit
maps on every representative, giving `Realizes.matched`. The ordinary
cover from `O.Measures` gives such a chart at every coset.
`Volume.atRational_of_measures` globalizes the matches and preserves the
prescribed rational graph and endpoint compatibility. The final
theorem applies this to the homogeneous measure in the chosen resolution
and to the special volume in the frame's inner model.
