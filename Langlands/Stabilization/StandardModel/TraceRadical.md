# Nilpotent elements of the trace radical

Let \(R\) denote the trace radical in the matrix Lie algebra of a
complex reductive group. Its representation on the coordinate space
has zero trace form by the equality of matrix and endomorphism trace.
Mathlib's `LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero`
gives a nilpotent action of the derived Lie algebra.

Every conjugate of a bracket in \(R\) is again a bracket in \(R\).
It therefore lowers the lower central series of that action.
`LoweringMatrices.zero` forces the bracket to vanish. Now the
nilpotent elements of \(R\) form a Lie subalgebra since the sum
of commuting nilpotent matrices is nilpotent. Engel's theorem gives
a nilpotent action of this subalgebra. It too is preserved by
conjugation, so the same flag argument forces every one of its
elements to be zero.
