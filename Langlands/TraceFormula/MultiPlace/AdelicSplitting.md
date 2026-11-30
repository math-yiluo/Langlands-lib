# A finite family of split factors of the adelic point group

For a finite family of commuting group insertions and matching coordinate projections, the
product of the insertions gives a continuous group homomorphism. Its composite with the
joint projection is the identity, as checked on one-coordinate insertions. The common
kernel of the projections supplies the complementary group. A point decomposes as the
insertion of its coordinate tuple times the element of the kernel obtained by removing
that tuple. The right invariance of a weight under each coordinate gives invariance under
their product.

For actual adelic points the finite-place insertions and projections are those of
`AdelicLocalInclusion`. The archimedean coordinate comes from `AdelicGroupProduct`.
The index type `Option places` uses `none` for the archimedean coordinate and
`some p` for the finite coordinate at `p`.
Evaluation at finite and infinite places checks that the two kinds of insertion have
trivial components in the other factor. These formulas extend the single-coordinate
splitting of `IsotypicTrace.PlaceProduct`.
