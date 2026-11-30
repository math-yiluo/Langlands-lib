# Cuspidal twisted trace vanishing from a single local factor

`cuspidalTwistedTrace_eq_zero_of_local` concerns a split test function on the
adelic points of a reductive group. At a finite place preserved by the twist,
assume its local factor has zero twisted trace in every irreducible admissible
representation for every invertible intertwiner. If the integrated global
action is trace class with cuspidal range and compactly supported convolutions
act compactly on the cuspidal space, then the trace of the global action
composed with the bounded covariant twist is zero.

This is the spectral step of the elliptic detection argument in Arthur and
Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula* (1989), Chapter 1, proof of Proposition 2.7, pp. 15–17. The Lean proof
applies local trace factorization to diagonal compressions of the twist.

`compression_trace_of_range` identifies the global trace with the trace
compressed to the full cuspidal space. The cuspidal orthogonal projection
intertwines right translation and its integrated action by
`fullAEL2CuspidalOrthogonalProjection_rightAction` and
`fullAEL2CuspidalOrthogonalProjection_integratedAction`. Thus the compressed
operator is the integrated cuspidal action composed with the compressed
twist, which still satisfies covariance.

`groupSchemeFullAEL2CuspidalDecomposition` decomposes the cuspidal space as an
internal Hilbert sum. On each irreducible summand, the orthogonal projection
intertwines the action because a unitary action leaves both the summand and its
orthogonal complement invariant. Commuting the projection with the weighted
orbit integral expresses the diagonal compression of the product as the
compressed integrated action composed with the compressed twist. The latter
is zero or injective since its kernel is closed and invariant.
`groupSchemeCuspidalLocalOccurrence` provides an irreducible admissible
representation for the finite place. For an injective compressed twist,
`IsotypicTrace.isotypicTraceFactorization_of_occurrence_generic` factors the
diagonal trace as the local twisted trace times a scalar from the other
places. Each diagonal trace is therefore zero. `hilbertSum_trace_hasSum`
sums them and gives the claimed global vanishing.
