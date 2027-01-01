# The common scalar in stabilizer transport

`innerTransportDensity` proves `InnerTransportDensityStatement` for
arbitrary left Haar measures on the admissible stabilizer and the rational
reference group. The scalar may depend on those measures. It is positive
and independent of the transport test.

By `Enlargement.Inner.localChartsAt`, admissibility gives compatible
charts at each completion. `LocalChartsAt.normalization` uses them to
choose local Haar measures with two properties. They give the specified
ratios on matched charts, and the outside identifications preserve the
corresponding local measures.

Apply `LocalNormalization.limits` to the given Haar measures. This
identifies the reference group with its closed adelic image and uses
`BoxMeasures.exists_common_scalar` on the two decompositions of box
masses. The outside comparison contributes the same scalar for all
tests. The remaining factors are the local ratios at the places in
the test, whose product is `TransportTest.factor`.
