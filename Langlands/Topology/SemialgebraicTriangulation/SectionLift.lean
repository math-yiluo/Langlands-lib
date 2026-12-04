import Langlands.Topology.FiniteSimplicialOpenStars
import Mathlib.Basic.Sign.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Lifting a triangulation through ordered continuous sections

This file states the lifting step in the triangulation of compact semialgebraic sets.
Let `L` be a finite abstract simplicial complex with barycentric realization `|L|`. Over
the open simplex of each face `τ` (the points whose nonzero barycentric coordinates are
exactly the vertices of `τ`) there are finitely many strictly ordered real functions,
continuous on the closure of that open simplex, whose extensions to a face of `τ` give
the functions over that face, and any two of which differ at some vertex of `τ`. A compact
set `S ⊆ |L| × ℝ` that is a union of graphs of these functions and of bands between them
over open simplices is then homeomorphic to the barycentric realization of a finite
simplicial complex, each open simplex of which is sent into a single graph or band. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Topology.SemialgebraicTriangulation

open AbstractSimplicialComplex

/-- Let `L` be a finite abstract simplicial complex on `Fin m`. For each finite set `τ` of
vertices let `ζ τ 0, …, ζ τ (l τ - 1)` be real functions on the realization `|L|`, and let
`S ⊆ |L| × ℝ`. Write `O τ` for the open simplex of `τ`: the points `x` of `|L|` whose
nonzero barycentric coordinates are exactly the vertices of `τ`. Assume, for faces `τ` of
`L`:

* each `ζ τ j` is continuous on the closure of `O τ`;
* `ζ τ 0 x < ζ τ 1 x < ⋯` for `x ∈ O τ`;
* for every face `ρ ⊆ τ` of `L` and `x ∈ O ρ`, the values `ζ τ j x` and the values
  `ζ ρ k x` form the same set;
* any two distinct functions `ζ τ j`, `ζ τ k` differ at the vertex point of some vertex
  `v` of `τ` (the point of `|L|` with barycentric coordinate `1` at `v`);

and assume `S` is compact and is a union of cells: whenever `x, y ∈ O τ` and `s - ζ τ j x`
and `t - ζ τ j y` have the same sign for every `j`, the point `(x, s)` lies in `S` exactly
when `(y, t)` does.

Then there are a finite abstract simplicial complex `K` on a finite ordinal and a
homeomorphism `h` from its barycentric realization onto `S` such that, for every face `σ`
of `K`, there is a finite set `τ` of vertices of `L` with `h` sending every point of the
open simplex of `σ` to a point `(x, t)` with `x ∈ O τ`, and with the signs of
`t - ζ τ j x` the same for all points of that open simplex. -/
def SectionLiftTriangulationStatement : Prop :=
  ∀ (m : ℕ) (L : AbstractSimplicialComplex (Fin m)) (l : Finset (Fin m) → ℕ)
    (ζ : (τ : Finset (Fin m)) → Fin (l τ) → L.FiniteRealization → ℝ)
    (S : Set (L.FiniteRealization × ℝ)),
    (∀ τ ∈ L, ∀ j, ContinuousOn (ζ τ j)
      (closure {x : L.FiniteRealization | positiveCoordinates x.1 = τ})) →
    (∀ τ ∈ L, ∀ x : L.FiniteRealization, positiveCoordinates x.1 = τ →
      StrictMono fun j => ζ τ j x) →
    (∀ τ ∈ L, ∀ ρ ∈ L, ρ ⊆ τ → ∀ x : L.FiniteRealization, positiveCoordinates x.1 = ρ →
      Set.range (fun j => ζ τ j x) = Set.range (fun k => ζ ρ k x)) →
    (∀ τ ∈ L, ∀ j k : Fin (l τ), j ≠ k → ∃ v ∈ τ, ∀ x : L.FiniteRealization,
      x.1 = Pi.single v 1 → ζ τ j x ≠ ζ τ k x) →
    IsCompact S →
    (∀ τ ∈ L, ∀ x y : L.FiniteRealization, positiveCoordinates x.1 = τ →
      positiveCoordinates y.1 = τ → ∀ s t : ℝ,
        (∀ j, SignType.sign (s - ζ τ j x) = SignType.sign (t - ζ τ j y)) →
        ((x, s) ∈ S ↔ (y, t) ∈ S)) →
    ∃ (N : ℕ) (K : AbstractSimplicialComplex (Fin N)) (h : K.FiniteRealization ≃ₜ S),
      ∀ σ ∈ K, ∃ τ : Finset (Fin m), ∀ y y' : K.FiniteRealization,
        positiveCoordinates y.1 = σ → positiveCoordinates y'.1 = σ →
        positiveCoordinates (h y).1.1.1 = τ ∧
        ∀ j : Fin (l τ), SignType.sign ((h y).1.2 - ζ τ j (h y).1.1) =
          SignType.sign ((h y').1.2 - ζ τ j (h y').1.1)

end Langlands.Topology.SemialgebraicTriangulation
