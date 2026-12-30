# Comparing outside measures through a common target

For two systems of `BoxMeasures`, `UnitScale` means that a comparison
outside some finite set preserves both the prescribed one-place masses
and the remaining outside mass. This condition uses real masses as in
`BoxMeasures.Scales`. It isolates the part of the special transport
normalization that can be compared across different stabilizers.

`OutsideEquiv.trans` composes comparisons over the same set. Restricting
to a single place commutes with composition, so preservation of the slice
masses is transitive by the formula for the image of an image.

`UnitScale.scales` applies `Scales.unique` to transfer the scalar one to
every comparison preserving the slices. Now suppose the systems for
\(S\) and \(T\) both satisfy `UnitScale` against the same system for
\(R\). Given a comparison from \(S\) to \(T\) preserving slices, take its
outside scalar \(c\) by Haar uniqueness. Enlarge its exceptional set and
that for the comparison from \(T\) to \(R\) to their union. `Scales.restrict`
keeps both scalars unchanged. The composite has scalar \(c\cdot 1\), so
comparison with the given normalization from \(S\) to \(R\) forces \(c=1\).
This proves `UnitScale.common_target`, including the case of the identity
comparison off a single place.

`Enlargement.Inner.TransportTest.unitScale` supplies the premise for
transport to the rational model. Fix a local normalization and a test
satisfying its prescribed limit with the given stabilizer and model
measures. Choose a compact outside identity neighbourhood. If the outside
scalar for this test is \(c\), `Scales.tendsto_box_ratio` and the local
normalization give limit \(c\prod a_p\). The given limit is \(\prod a_p\).
The local Gram determinants are nonzero, so this product is positive and
can be cancelled. The comparison preserves the slices by the preservation
property of the local normalization.
