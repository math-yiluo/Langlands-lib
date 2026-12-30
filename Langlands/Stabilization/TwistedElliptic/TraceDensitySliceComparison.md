# One-place comparisons and tube ratios

For subgroups \(S,T\) of the adelic points of a group scheme \(H\) over a
number field, `SliceComparison` isolates the local input needed for
[adelic transport](AdelicTransportSteps.md). At a place \(p\), with one
matrix representation on both sides, it requires the existence of
`RatioAt` charts of the same dimension with nonzero Gram determinants.
For **every** such pair, the source slice mass divided by the target
slice mass must tend to the corresponding density quotient as the
radius tends to zero from above. `sliceMass` measures the preimage on
the one-place subgroup and takes `ENNReal.toReal`, which sends infinity
to zero.

Assume \(H\) affine. For `SliceComparison.preserves`, also assume it is
locally of finite type and take `BoxMeasures` on both sides. Transport
a source chart through the restriction of an outside conjugation to
a place outside the exceptional set. The conjugation
matrix in the given representation identifies the trace pairings, so
the transferred chart gives ratio one. Haar uniqueness in
[InnerLocalPreservation](InnerLocalPreservation.md) then gives equality
of the real masses of every set and its image. This applies to the
identity on coincident outside groups by using the conjugating element
\(1\).

For `SliceComparison.compare`, regard the common away group as the
outside group for a singleton. Apply the box formula for tubes from
[AdelicStabilizerSlice](AdelicStabilizerSlice.md) on both sides.
Assume the identity equivalence identifies real outside masses.
`localRatio_agrees` cancels the common positive mass of the compact
identity neighborhood in the two tube formulas. For a tube over
\(\{1\}\), the preimage on the slice is exactly the chart image of
the ball. Since `Compare` puts the target tube in the numerator, use
`SliceComparison` from \(T\) to \(S\). The calculation works at both
infinite and finite places.
