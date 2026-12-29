# Reduction of the trace radical to a split torus

For a matrix representation \(\rho\) of an affine group scheme over
\(k\), `traceRadical ρ K` is the subspace of the dual-number Lie algebra
over \(K/k\) cut out by
\[
  \operatorname{tr}(d\rho(X)d\rho(Y))=0\quad\text{for all }Y.
\]
The two results concern \(K=k\), characteristic zero, a connected
reductive group, and a closed embedding \(\rho\).

`central_of_trace_eq_zero` places this radical in the Lie center.
Give \(k^n\) the Lie module structure defined by the matrix differential.
The orthogonal complement \(I\) of the whole Lie algebra under its
module trace form is an ideal by invariance. The usual matrix trace
formula puts the given vector in \(I\). The trace form for the restriction
to \(I\) vanishes. Mathlib's Cartan criterion
`LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero` therefore
makes the derived ideal \([I,I]\) act nilpotently. Its image is a space
of nilpotent tangent endomorphisms closed under brackets with the whole
tangent image. The theorem
`MatrixRepresentation.eq_one_of_nilpotent_normalized` for a group with
trivial unipotent radical forces every vector in this derived ideal to
vanish. Hence \(I\) is solvable, and `radical_le_center_of_hasTrivialUnipotentRadical`
gives centrality.

When \(k\) is separably closed, `torus_factor_of_trace_eq_zero` chooses a
split maximal torus. A central vector has adjoint weight zero. By
`adjointWeightSpace_zero_eq_torusRange` it lifts through the differential
of the torus inclusion. A splitting isomorphism then supplies a preimage
in the tangent space of a standard split torus. The calculation of the
pairing on this torus is separate.
