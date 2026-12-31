# From ordinary one-place measures to special tubes

`specialOnePlaceDensity_of_slices` reduces the one-place statement to
independence of the connected ambient class order and existence of a
simultaneous family of ordinary slice measures. `HasSliceFamily` expresses
the second input. It asks for one Haar measure for each representative
and each place. For every closed ambient embedding, all pairs of
representatives satisfy `SliceComparison` in this family.

The proof uses `Realizes.stab_eq` to identify the family of ordinary
stabilizers with the family at the special lifts. At the representative
\(1\) the lift is the constant point defined by \(w\).
`BaseIdentification.localChartsAt` supplies common charts against the
rational model there. `LocalChartsAt.match_source` takes the two measures
provided by these charts at a place and multiplies both by the positive
Haar scalar giving the prescribed ordinary measure on the source. This
leaves the comparison unchanged. Thus there is a single family on the
model against which the base measures satisfy all matched comparisons.

`compare_of_sliceFamily` uses `SliceMatch.trans` through the base to give
those same comparisons from every representative. The input on the
ordinary side applies because the first representation of a matched pair
is closed. This step bypasses any need for separate admissibility of the
lifts. The box measures use the given global transports and the prescribed
one-place measures.

For two stabilizers equal away from \(v\), use the identity on those
outside groups. `SliceComparison.preserves` with conjugator one gives
preservation on every slice away from \(v\). `IsTransport.scales_of_match`
therefore identifies the two outside factors. `SliceComparison.compare`
uses the ordinary comparison from the **second** representative to the
**first** at \(v\), with the requested closed embedding. The quotient of
tube masses tends to the second trace density divided by the first. The
change of subgroup coordinates uses `exists_transfer`, which preserves
the ambient image of the entire compact identity neighbourhood supplied
in the statement.
