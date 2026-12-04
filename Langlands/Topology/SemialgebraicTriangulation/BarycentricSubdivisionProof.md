# Proof of the barycentric subdivision statement

`Langlands.Topology.SemialgebraicTriangulation.barycentricSubdivision` proves
`Langlands.Topology.SemialgebraicTriangulation.BarycentricSubdivisionStatement` from the
module `Langlands.Topology.SemialgebraicTriangulation.BarycentricSubdivision`, exactly as
stated and with no extra hypothesis. The witness is the barycentric subdivision described
there: its vertices are the faces of `L` and its faces are the nonempty chains of faces of
`L` (M. Coste, *An introduction to semialgebraic geometry*, 2002, §3.2.1). The proof is
self-contained and follows the outline below. The auxiliary declarations are in the
namespace `Langlands.Topology.SemialgebraicTriangulation.BarycentricSubdivisionProof`.

Throughout, realizations are `AbstractSimplicialComplex.FiniteRealization` from
`Langlands.Topology.FiniteSimplicialOpenStars`: points are nonnegative vectors with
coordinate sum `1` whose support `positiveCoordinates` is a face.

## A general vertex labelling

The construction is carried out for finite vertex types `V` and `W` and a map
`f : W → Finset V`. The proof applies it when `f` is injective and its range is the set of
faces of `L`.

- `IsInclusionChain f S` says the sets `f w` for `w ∈ S` are pairwise comparable under
  inclusion. `IsInclusionChain.exists_top` gives a nonempty chain a largest member `t`, one
  where `#(f t)` is largest. Then `biUnion_eq_of_top` shows `S.biUnion f = f t`.
- `chainComplex f` is the abstract simplicial complex on `W` whose faces are the nonempty
  chains. Chains are closed under passing to nonempty subsets, and every singleton is a
  chain, so this is an `AbstractSimplicialComplex`.
- `barycenter s` is the vector with value `1 / #s` on `s` and `0` elsewhere.
  `barycentricMap f` is the linear map `μ ↦ ∑ w, μ w • barycenter (f w)`, defined with
  `Fintype.linearCombination`. It is continuous because its domain is finite-dimensional.

The basic computations:

- `sum_barycentricMap`: if every `f w` is nonempty, the coordinate sum of the image equals
  the coordinate sum of `μ`.
- `positiveCoordinates_barycentricMap`: for nonnegative `μ`, the support of the image is
  `(positiveCoordinates μ).biUnion f`. A sum of nonnegative terms is positive exactly when
  one term is, and `μ w * barycenter (f w) v > 0` exactly when `μ w > 0` and `v ∈ f w`.

If `μ` lies in the realization of `chainComplex f`, its support is a nonempty chain with
largest member `t`, so the image has support `f t`. When every `f w` is a face of `L`,
`barycentricMap_mem_realizationSet` puts the image in the realization of `L`. This defines
`realizationMap`.

## Injectivity

`barycentricMap_injective_aux` proves, by induction on the size of the support of `μ`, that
`barycentricMap f μ = barycentricMap f ν` implies `μ = ν`. This holds for nonnegative `μ`
and `ν` whose supports are chains, when `f` is injective and every `f w` is nonempty.

- If the support of `μ` is empty, then `μ = 0`. The image is `0`, so the union of the sets
  `f w` over the support of `ν` is empty, and the support of `ν` is empty as well.
- Otherwise let `t` be the largest member of the support of `μ`, so the common image `y`
  has support `f t`. The support of `ν` is a nonempty chain whose largest member `t'` has
  `f t' = f t`, hence `t' = t` by injectivity.
- Coefficient comparison: on `f t`, the image of `μ` is at least `μ t / #(f t)`
  (`coeff_le_barycentricMap`). The bound is attained at a vertex of `f t` lying in no
  other set of the chain (`exists_private_vertex`, `exists_barycentricMap_eq_coeff`): the
  other members of the chain have a largest member, whose set is a proper subset of
  `f t`. Hence `μ t / #(f t)` and `ν t / #(f t)` are both the minimum of `y` on `f t`, and
  `μ t = ν t`.
- Setting the `t`-coordinate to `0` in both vectors (`Function.update`) leaves nonnegative
  vectors with chain supports. Their images are both `y - μ t • barycenter (f t)`, and the
  support of the first has one element fewer. The induction hypothesis makes them equal,
  so `μ = ν`.

## Surjectivity

`exists_barycentricMap_eq_aux` assumes every face of `L` is some `f w`. It proves, by
induction on a bound for the size of the support, the following. Every nonnegative `y`
whose support is empty or a face of `L` is `barycentricMap f μ` for a nonnegative `μ`
whose support is a chain, with `f w` contained in the support of `y` for each `w` in the
support of `μ`.

- If the support of `y` is empty, take `μ = 0`.
- Otherwise let `A` be the support, `c > 0` the minimum of `y` on `A`, attained at `v₀`,
  and `t` the index with `f t = A`. Put `y' = y - (c · #A) • barycenter A`. Then
  `y' = y - c` on `A` and `y' = 0` off `A`. So `y'` is nonnegative and its support lies in
  `A` minus `v₀`; it is therefore empty or a face of `L`, by downward closure.
- The induction hypothesis gives `μ'` for `y'`. Then `μ = μ' + Pi.single t (c · #A)` has
  image `y`. Its support is the support of `μ'` with `t` added, still a chain, because each
  `f w` in the support of `μ'` lies in the support of `y'`, inside `A = f t`.

For a point `y` of the realization of `L`, the resulting `μ` has coordinate sum `1` by
`sum_barycentricMap`. Its support is therefore nonempty, so `μ` lies in the realization of
`chainComplex f`. Together with injectivity this is `bijective_realizationMap`.

## The homeomorphism

`realizationSet_eq` writes the realization of a finite complex as the intersection of the
standard simplex (nonnegative vectors with coordinate sum `1`) with the finite union, over
the faces `s`, of the coordinate subspaces `{x | x w = 0 for w ∉ s}`. A vector of the
standard simplex whose support lies in a face has a face as support, by downward closure.
This set is closed and lies in the box `Set.Icc 0 1`, so `isCompact_realizationSet` shows
it is compact. The realization of `L` is a subspace of a Hausdorff space. Hence the
continuous bijection `realizationMap` is a homeomorphism by
`Continuous.homeoOfEquivCompactToT2`; this is `realizationHomeomorph`.

## The statement

For `L` on `Fin m`, let `F` be the finset of faces of `L` and `m' = #F`. Let
`f : Fin m' → Finset (Fin m)` send `i` to the face `F.equivFin.symm i`, which is injective
with range the set of faces. Take `L' = chainComplex f` and `φ = realizationHomeomorph`.
For a face `σ` of `L'` with largest member `t`, take `τ = f t`:

1. a point `x` with support `σ` has image with support `σ.biUnion f = f t`;
2. the vertex `t ∈ σ` is sent to `barycenter (f t)`. Its support is
   `{t}.biUnion f = f t`.

Both use `positiveCoordinates_barycentricMap`; the second also uses
`positiveCoordinates_single`, the support of `Pi.single t 1` being `{t}`.
