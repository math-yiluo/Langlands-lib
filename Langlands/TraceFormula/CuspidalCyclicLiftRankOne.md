# Proof of the local comparisons for the rank-one cyclic lift

`Langlands.TraceFormula.cuspidalCyclicLiftRankOneLocalComparison` proves
`CuspidalCyclicLiftRankOneLocalComparisonStatement` at its three universe parameters.
The proof reads the local scalar actions from the two global central characters via
`localComponent_hasCentralCharacter` and
`representation_scalar_of_hasCentralCharacter`. In `GL₁` the scalar of the determinant
is the original matrix. A nonzero vector spans a stable line, so irreducibility makes
it span the whole space.

At a split place `completionMap_bijective_of_cyclicShiftSplit` gives a degree-one
completion. `localNorm_units_completionMap_of_finrank_eq_one` identifies its local
norm on embedded units with the identity. Any linear equivalence of the two lines
then intertwines the actions, whose scalar characters are equal.

At a place with one completion above, `tensorUniqueCompletion` identifies the tensor
algebra with the upper completion. Its bicontinuity transports admissibility. The
norm of the upper determinant, pulled back to the tensor algebra, agrees with the
tensor algebra norm by `Algebra.norm_eq_of_algEquiv`. The one-dimensional trace
identity `isSigmaLift_normComp_of_scalar` now applies with the identity intertwiner
and scalar one for every pair of Haar measures.
