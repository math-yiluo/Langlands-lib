# From local measures to special transport tests

Fix an inner form of an enlargement and a geometric adelic point \(x\).
The two adelic subgroups are its stabilizer and the adelic image of the
connected stable model in the enlargement.

`Enlargement.Inner.LocalNormalization` consists of left Haar measures on
the one-place subgroups on both sides with two properties.

* For each pair of matched representations and every chart comparison at
  a place, the quotient of local masses tends to the indicated trace
  density ratio as the radius decreases to zero.
* Wherever an outside map is defined, its one-place restrictions preserve
  these measures in real masses.

These are local conditions extracted from the special transport comparison
in `SpecialTransport`. They refer to every allowed chart pair and every
allowed outside map.

## Passage to the global limit

`OutsideMap.comparison` promotes the homeomorphism in the outside map to a
support-preserving topological group isomorphism. At each place, `OutsideMap.local_formula`
identifies the local projection after an injective extension of coefficients
with conjugated transport, a group isomorphism. This proves both preservation
of products and reflection and preservation of the identity in that factor.
Equality at all places gives equality of adelic points. `RatioAt.subsets` checks that the chart tubes with thickening set
\(\{1\}\) lie in their respective one-place subgroups.

`LocalNormalization.limits` takes arbitrary left Haar measures on the
stabilizer and on the adelic points of the connected model. Identify the
latter group with its closed image using the closed immersion. Pushing
its Haar measure first to this image and then into the ambient group
agrees with the pushforward in the test quotient. Both subgroups are
closed and are defined by local conditions by `InnerStabilizerLocal`.
Thus `IsPlacewise.boxMeasures` applies to both. The second local condition
allows `BoxMeasures.exists_common_scalar` to supply a single positive
scalar for every test. The first local condition and
`BoxMeasures.Scales.tendsto_box_ratio` give the required limits with that
scalar times the product of trace ratios.

## Existence of a test

`transportTest_of_local` assumes a finite set and a correction satisfying
`CentralAway`, and existence of chart comparisons at each place for each
matched pair. `exists_outsideMap_of_centralAway` gives the outside map,
`innerMatched` gives a matched pair, and a choice of chart comparisons
supplies the remaining fields. Neither this construction nor the reduction
of the limits proves the local or arithmetic hypotheses.
