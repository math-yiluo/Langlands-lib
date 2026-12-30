# Compatible measures for the full adelic orbit

Let \(Z\) be the canonical positive split centre of the connected reductive
group \(G\) and \(U=Z^\theta\). Equip \(Z\) with `positiveCentreHaarMeasure`,
normalized by the ambient and norm-one Haar measures. A `CentreMeasures`
pair consists of Haar measure on \(U\) and a compatible measure on
\(U\backslash Z\). Any choice of the former extends to such a pair by
`exists_centreMeasures`. Indeed \(Z\) is closed by the closed image theorem
for the positive points of the canonical split torus and \(U\) is closed
by the fixed point equation. Commutativity gives right invariance, so
`compatibleMeasureExists` applies.

Fix a rational point \(d\). Let \(C\) and \(B\) be its twisted centralizers
in the norm-one group \(H\) and the full adelic group \(A\). Given
`OrbitalMeasures` on the norm-one side, use the two products of
`FullCentralizer` to transport measures as follows.

* `fullCentralizerMeasure` pushes the product of the fixed Haar measure
  and the centralizer measure on \(C\) onto \(B\).
* `fullOrbitMeasure` pushes the product of the measure on \(U\backslash Z\)
  and the orbital measure on \(C\backslash H\) onto \(B\backslash A\).

`fullOrbitMeasure_compatible` proves the Weil formula for these measures
and the given Haar measure on \(A\). First `productQuotientMeasure_isCompatible`
gives the Weil formula on \(Z\times H\) for the subgroup \(U\times C\).
Then `isCompatible_map_equiv` transports all three measures under
multiplication and the corresponding subgroup and quotient maps.
Composition of pushforwards gives exactly the two measures above, while
`measurePreserving_adelicCentreProduct` identifies the ambient measure.
