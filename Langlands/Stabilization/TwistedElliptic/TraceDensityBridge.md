# Local comparison through an intermediate subgroup

`SliceMatch p m n ρ τ` requires a nondegenerate pair of charts for the
one-place subgroups and the `RatioAt` limit for every such pair. It
compares the masses of the tubes with outside set \(\{1\}\), pulled back
to the respective subgroups. The first mass is divided by the second.
The representations may have different ambient groups. This form of the
condition allows a comparison in a single ambient group to be followed by
one between matched representations of different groups.

`SliceMatch.trans` first uses `Chart.exists_transition_same` on the middle
subgroup. The two witnesses have the same middle matrix map, so the
transition differentials identify their parameter spaces. Equality of
finite dimensions allows the outer charts to be paired. Given any other
pair of outer charts, comparison on the first subgroup gives the same
dimension again. Insert the original middle chart into this pair. Its
positive trace density cancels from the product of the two density
ratios. The first mass quotient tends to a positive limit, hence the
middle mass is nonzero for sufficiently small positive radii. It too
cancels, yielding the required limit. Both kinds of places use the
normed field and multiplicity of `RatioAt`.

`SliceMatch.smul` rescales both measures by the same positive real
scalar. The scalar cancels identically in real masses. This permits an
independently chosen reference Haar measure on the first subgroup.
