import Langlands.Topology.FiniteSimplicialOpenStars
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Barycentric subdivision of a finite simplicial complex

The statement below records the two properties of the barycentric subdivision of a finite
abstract simplicial complex used in the triangulation of compact semialgebraic sets: the
subdivision has a homeomorphic barycentric realization, each of its open simplices lies in
one open simplex of the original complex, and that open simplex also contains the image of
one vertex of the subdividing simplex (the barycenter of the carrier). -/

noncomputable section

open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Topology.SemialgebraicTriangulation

open AbstractSimplicialComplex

/-- Every finite abstract simplicial complex `L` on a finite ordinal has a subdivision
`L'`: a finite abstract simplicial complex on a finite ordinal together with a
homeomorphism `φ` of barycentric realizations such that, for every face `σ` of `L'`,
there is a finite set `τ` of vertices of `L` for which

* every point of the open simplex of `σ` (the points whose nonzero barycentric
  coordinates are exactly the vertices of `σ`) is sent by `φ` into the open simplex of
  `τ`, and
* some vertex `v` of `σ` is sent by `φ` into the same open simplex of `τ`.

The barycentric subdivision has these properties: `φ` is the linear extension of the map
sending the vertex attached to a face of `L` to its barycenter, `τ` is the largest face in
the chain `σ`, and `v` is the vertex attached to `τ`. -/
def BarycentricSubdivisionStatement : Prop :=
  ∀ (m : ℕ) (L : AbstractSimplicialComplex (Fin m)),
    ∃ (m' : ℕ) (L' : AbstractSimplicialComplex (Fin m'))
      (φ : L'.FiniteRealization ≃ₜ L.FiniteRealization),
      ∀ σ ∈ L', ∃ τ : Finset (Fin m),
        (∀ x : L'.FiniteRealization, positiveCoordinates x.1 = σ →
          positiveCoordinates (φ x).1 = τ) ∧
        ∃ v ∈ σ, ∀ x : L'.FiniteRealization, x.1 = Pi.single v 1 →
          positiveCoordinates (φ x).1 = τ

end Langlands.Topology.SemialgebraicTriangulation
