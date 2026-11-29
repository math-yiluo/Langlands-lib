# Projection of a common vector to an irreducible summand

The theorem `exists_commonVectorSummand` applies to a unitary action presented as a
Hilbert sum of closed irreducible subspaces. A common nonzero vector in the ranges
of local intertwiners produces a nonzero intertwiner into a single summand for every
local action. If the common vector has specified eigenvalues under central elements,
those elements act by the same scalars throughout the summand.

The Hilbert sum has dense algebraic span, so some summand has nonzero orthogonal
projection of the common vector. The projection commutes with the action by
`starProjection_commute`. Composing each local map with this projection preserves
equivariance, and its range contains the same nonzero projected vector. The joint
eigenspace inside the summand is closed and invariant because the elements are
central. Irreducibility makes that eigenspace the entire summand.

The proof `divisionAutomorphicGlobalization` applies this projection to the common
periodization vector.
