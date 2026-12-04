# Affine chains and their barycentric subdivision

This module provides the combinatorial part of barycentric subdivision: the
subdivision and the subdivision homotopy of linear chains, as in Hatcher,
*Algebraic Topology*, Section 2.1, proof of Proposition 2.21, step (2). The
subdivision follows Hatcher's recursion; the homotopy is a variant of his cone
construction (see below).

## Chains of vertex tuples

Let `Y` be a type. An affine simplex with `k` vertices in `Y` is recorded by its
vertex tuple `Fin k → Y`. `Langlands.Topology.AffineChain.Chain Y k` is the free
abelian group `(Fin k → Y) →₀ ℤ` on these tuples. The indexing counts vertices,
so chains with `k + 1` vertices are the usual `k`-dimensional chains. Chains with
no vertices form a copy of `ℤ`. With this augmented indexing, `bd 0` is the
augmentation and the recursions below need no special case in low degrees.

* `bd k : Chain Y (k + 1) →ₗ[ℤ] Chain Y k` is the alternating sum of the faces
  `v ∘ Fin.succAbove i` (`bd_single`).
* `bd_bd` proves `bd k (bd (k + 1) z) = 0`. On a basis element, the double sum
  over pairs of face indices cancels in pairs. The involution `swapFace` matches
  `(i, j)` with the pair giving the same twice-deleted tuple
  (`succAbove_comp_succAbove`, the first simplicial identity) and the opposite
  sign. `Finset.sum_involution` then gives zero.
* `cone y` puts `y` in front of every tuple (`Fin.cons y`). `bd_cone_zero` and
  `bd_cone` prove `bd 0 (cone y z) = z` and
  `bd (k + 1) (cone y z) = z - cone y (bd k z)`.
* `push f k` is the pushforward of chains along a map `f : Y → Y'`. `push_bd` and
  `push_cone` prove that it commutes with `bd` and `cone`.

## Subdivision and the subdivision homotopy

Now let `Y` be a convex space over `ℝ` (`Convexity.ConvexSpace ℝ Y`). `bary v` is
the barycenter of the tuple `v`: the convex combination of the vertices with the
weights of `StdSimplex.barycenter`.

* `sd k : Chain Y k →ₗ[ℤ] Chain Y k` is the identity for `k = 0` and is given on
  basis elements by `sd (k + 1) [v] = cone (bary v) (sd k (bd k [v]))`
  (`sd_succ_single`). This is Hatcher's recursion `S λ = b_λ (S ∂λ)`, starting
  from the identity on the augmentation degree.
* `T k : Chain Y k →ₗ[ℤ] Chain Y (k + 1)` is `0` for `k = 0` and is given by
  `T (k + 1) [v] = cone (bary v) ([v] - sd (k + 1) [v] - T k (bd k [v]))`
  (`T_succ_single`).

The homotopy `T` is a variant of Hatcher's cone construction, not his formula.
Hatcher sets `T λ = b_λ (λ - T ∂λ)`; the recursion here also subtracts the
subdivided chain `sd [v]` inside the cone. The two recursions define different
maps on the free chain groups: on a single vertex `[v]`, Hatcher's formula gives
the degenerate simplex `[v, v]`, while here `sd [v] = [v]`, so the chain inside
the cone is `0`. Both satisfy the homotopy formula below. With the subtraction,
the chain inside the cone is a cycle, so the boundary of the cone is that chain
itself (`bd_cone`); Hatcher's version instead uses `S λ = b_λ (S ∂λ)` to
recognise the term `b_λ (S ∂λ)` as `S λ`.

`bd_sd` proves `bd k (sd (k + 1) z) = sd k (bd k z)`, by induction on `k`, from
`bd_cone` and `bd_bd`. `bd_T` proves the homotopy formula
`bd (k + 1) (T (k + 1) z) + T k (bd k z) = z - sd (k + 1) z`. The proof is by
induction on `k` and then on `z` (`Finsupp.induction_linear`). On a basis
element it uses `bd_cone`, `bd_sd` and the induction hypothesis applied to
`bd [v]`, whose boundary vanishes; together these show that the chain
`[v] - sd [v] - T k (bd [v])` inside the cone is a cycle.

## Naturality along affine maps

For a map `f` with `IsAffineMap ℝ f`, `bary_map` proves
`f (bary v) = bary (f ∘ v)` (`IsAffineMap.map_iConvexComb`). `push_sd` and
`push_T` prove that `push f` commutes with `sd` and `T`, by induction on the
number of vertices.

Singular subdivision and its homotopy are obtained by pushing these
constructions forward: a singular simplex `σ : simplex n → Y` sends the
subdivided chain and the homotopy chain of the identity affine simplex of the
standard simplex `simplex n` to singular chains of `Y` (`ev σ` in
`Langlands.Topology.SingularChain`, Hatcher's step (3)). The mesh estimate for
subdivisions of the standard simplex is in `Langlands.Topology.AffineChainMesh`.
