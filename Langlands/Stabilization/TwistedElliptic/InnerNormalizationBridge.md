# Outside scales for special transports

`Enlargement.Inner.IsTransport.scales_of_match` takes two transports to
stabilizers in the same ambient inner model. Suppose the prescribed
one-place Haar measures on both stabilizers satisfy `SliceMatch` against
a single family of model measures, for every matched pair of embeddings.
Then any outside comparison of the stabilizers preserving the prescribed
slice masses has outside scalar one. The theorem assumes only the independence of
the ambient class order for the rational model among identity resolutions
as its arithmetic input.

Each `IsTransport` gives a test and a connected Tamagawa measure on the
rational model group. `IsConnectedTamagawa.eq_of_order` uses independence
of the order of the ambient class group across identity resolutions to
identify their covolumes. The denominator in both orders is the cardinality
of the same localization kernel. Uniqueness for that positive covolume
follows from `connected_existsUnique_isCovolume`.

`model_boxMeasures` transports this common measure to the model image
by the closed embedding and applies `IsPlacewise.boxMeasures` with the
specified local measures. For either stabilizer, `LocalNormalization.ofCompare`
uses the local comparisons to deduce preservation under the outside map
of the test. `TransportTest.unitScale` then identifies the outside scalar
for that comparison. `UnitScale.common_target` compares the stabilizers
through the model, allowing the two tests to have different exceptional
sets, charts and representations. These steps use only the given transport
witnesses and local comparisons. They need no admissibility of the points
or measure on a quotient space.
