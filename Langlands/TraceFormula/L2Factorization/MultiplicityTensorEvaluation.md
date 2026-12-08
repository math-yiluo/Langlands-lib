# Tensor evaluation for a finite-dimensional multiplicity space

Let a group act unitarily on a complex Hilbert space \(H\), and let \(W\)
be a closed invariant subspace with topologically irreducible restricted
action. Fix a unit vector \(w_0\) in \(W\). For a closed subspace \(E\) of
\(H\), the multiplicity space consists of the values \(T(w_0)\) of bounded
complex-linear intertwiners \(T:W\to H\) with image in \(E\).
`multiplicityTensorEvaluation` sends \(w\otimes m\) to \(T_m(w)\), where
\(T_m\) is the intertwiner determined by \(m\).
The real translation acts on the \(W\) factor. A bounded operator preserving
\(E\) and commuting with the real translations acts through the multiplicity
factor. The latter identity follows by evaluating the composed intertwiner at
the chosen unit vector.

`multiplicityTensorEquiv` proves this evaluation is a linear equivalence
when the multiplicity space is finite-dimensional and the values of the
intertwiners have dense span in \(E\). Schur orthogonality identifies the
adjoints of the intertwiners attached to an orthonormal multiplicity basis
with its coordinate extraction maps. The resulting sum of tensor coordinates
is a left inverse. The product in the other order is a bounded operator that
agrees with the identity on the values of all intertwiners. It therefore
equals the identity on their closed span.

`closure_span_values_of_le` transfers the density condition to a closed
invariant subspace \(F\subseteq E\). Unitarity makes the orthogonal projection
onto \(F\) commute with the action, so it carries each intertwiner to an
intertwiner with image in \(F\).
