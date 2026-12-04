# Singular chains and their barycentric subdivision

This module defines singular chains of a topological space `Y` directly from
continuous maps, and singular barycentric subdivision with its chain homotopy to
the identity. It follows Hatcher, *Algebraic Topology*, Section 2.1, proof of
Proposition 2.21, step (3), applied to the affine operators of
`Langlands.Topology.AffineChain`; since the affine homotopy `T` there is a variant
of Hatcher's (it also subtracts the subdivided chain inside the cone), the
singular homotopy `ST` is the corresponding variant. The singular chains here are not
identified with any simplicial-set construction; the identification with the
singular simplicial set is made where it is used
(`Langlands.Cohomology.SingularCochainSheaf.GlobalSectionsProof`).

## Definitions

* `simplex k` is the standard simplex `Convexity.StdSimplex ℝ (Fin (k + 1))`, with
  vertices `vert k j = StdSimplex.single j`.
* `SChain Y k = C(simplex k, Y) →₀ ℤ` is the group of singular `k`-chains.
* `aff w : C(simplex k, simplex n)` is the affine map sending the `j`-th vertex to
  `w j` (`aff_single`), namely `s ↦ iConvexComb s w`. Its continuity
  (`continuous_iConvexComb`) is checked on weights, through the embedding
  `StdSimplex.isEmbedding_toFun_comp_weights`. `aff (vert k)` is the identity
  (`aff_vert`), and `aff_comp_aff` composes two such maps.
* `face i = StdSimplex.map i.succAbove` is the `i`-th face map, and
  `aff_comp_face` gives `aff w ∘ face i = aff (w ∘ i.succAbove)`.
* `sbd k : SChain Y (k + 1) →ₗ[ℤ] SChain Y k` is the alternating sum of the faces
  `σ ∘ face i` (`sbd_single`).

## Pushing affine chains forward

A singular simplex `σ : C(simplex n, Y)` sends an affine chain of `simplex n`
(`Langlands.Topology.AffineChain.Chain`) to a singular chain:
`ev σ k [w] = [σ ∘ aff w]` (`ev_single`). `idChain k` is the affine chain of the
vertex tuple `vert k`, and `ev σ k (idChain k) = [σ]` (`ev_idChain`). `sbd_ev`
shows that `ev σ` intertwines the affine boundary `bd` and `sbd`, by
`aff_comp_face`. `ev_comp_aff` rewrites `ev (σ ∘ aff u)` as `ev σ ∘ push (aff u)`.
`exists_of_mem_support_ev` shows that every simplex occurring in `ev σ k z` is
`σ ∘ aff w` for a tuple `w` occurring in `z`.

## Subdivision and homotopy

* `SSd k [σ] = ev σ k (sd (k + 1) (idChain k))` is singular barycentric
  subdivision.
* `ST k [σ] = ev σ (k + 1) (T (k + 1) (idChain k))` is the subdivision homotopy.

Here `sd` and `T` are the operators of `Langlands.Topology.AffineChain`. Since
`aff w` is affine, `push_sd` and `push_T` give `SSd_ev` and `ST_ev`:
`SSd k (ev σ k z) = ev σ k (sd (k + 1) z)`, and similarly for `ST`.

`sbd_SSd` proves that `SSd` commutes with the boundary. `sbd_ST` proves the
homotopy formula `sbd (k + 1) (ST (k + 1) z) + ST k (sbd k z) = z - SSd (k + 1) z`.
Both proofs work on a single simplex `σ`, write `[σ]` as `ev σ k (idChain k)`,
and transport `bd_sd` and `bd_T` along `ev σ` with `sbd_ev`, `SSd_ev` and `ST_ev`.
`SSd_iterate_single` shows that the `m`-fold subdivision of `[σ]` is
`ev σ k ((sd (k + 1))^[m] (idChain k))`.
