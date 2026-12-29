# Local trace ratios imply preservation by outside maps

`Enlargement.Inner.LocalNormalization.ofCompare` takes one Haar measure on
each one-place subgroup on either side. Suppose that every matched pair
admits local ratio data at each place and that for all such data the
quotient of the corresponding masses tends to the specified ratio. Then
the preservation required in `LocalNormalization` follows.

## Transferred local tests

For a given outside comparison and a place off its exceptional set, take
the one-place restriction of the comparison. `Matched.conjugate_at_place`
from `InnerMatchedAlgebra` supplies simultaneous conjugacy, which persists
upon restriction by `OutsideEquiv.conjugate_single`. The right inclusion
of the completion into the tensor algebra is injective.

In `LocalRatio.transfer` we use a linear functional on the coefficient
algebra taking $1$ to $1$, which exists since this algebra is nontrivial
over a field. Transfer the source chart along the isomorphism as in
`TraceDensityScalarExtension`. Its Gram matrix is unchanged, so the
original and transferred charts have the same positive density. This
gives a local test of ratio one with the original source tubes. Inside
the subgroups the target tubes are exactly their images. `RatioAt.transfer`
applies this argument with the field and multiplicity at the given
place, giving `OutsideMap.ratio_one` for the comparison in question.

## The Haar scalar

Choose a matched pair by `innerMatched` and use the assumed chart
existence to start the transfer. By the comparison hypothesis, the
ratio of the masses of the source tubes and their images tends to one.
`image_mass_of_ratio_one` shows that this suffices for equality of real
masses on all corresponding sets. Indeed, the pushforward measure is a
scalar multiple of the target Haar measure by Haar uniqueness. The
limit of one ensures that the quotient is eventually nonzero and hence
so is its denominator. Cancelling gives the same scalar for every
sufficiently small radius, so the scalar equals one. The map is a
measurable embedding, which permits the image calculation on arbitrary
sets.

This gives the preservation field of `LocalNormalization`. Existence
of the starting charts and of measures realizing the trace ratios
remain hypotheses.
