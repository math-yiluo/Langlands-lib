# Local contractibility of finite simplicial realizations

`Langlands.Topology.FiniteSimplicialLocalContractibility` proves that finite
simplicial realizations, and hence all finitely triangulated spaces, are
strongly locally contractible: every point has a basis of contractible open
neighborhoods (Mathlib's `StronglyLocallyContractibleSpace`).

## Main declarations

- The instance `StronglyLocallyContractibleSpace K.FiniteRealization` for an
  abstract simplicial complex `K` on a finite vertex type `V`, whose finite
  realization (Library `Langlands.Topology.FiniteSimplicialOpenStars`) is the
  set of points of the standard simplex in `V → ℝ` whose support is a face of
  `K`.
- `FiniteTriangulation.stronglyLocallyContractibleSpace T`: a space with a
  finite triangulation `T` (`Langlands.Topology.CompactRealAlgebraicTriangulation`)
  is strongly locally contractible.

## Proof

At a point `x` of the realization, consider the points of the realization whose
support contains the support of `x` and that lie in the metric ball of radius
`r` about `x`. These sets are open and form a neighborhood basis of `x`. Each is
star-convex at `x` in the ambient coordinates: along the segment from `x` to
such a point `y`, the support stays inside the support of `y` (so the segment
stays in the realization) and contains the support of `x`, and the segment stays
in the ball. Star-convex sets are contractible. The property transports through
the homeomorphism of a triangulation.
