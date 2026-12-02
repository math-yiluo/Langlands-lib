# A summand of `L²([G])` containing the local components of an irreducible subspace

Module: `Langlands.TraceFormula.TwoPlaceBasePoint`.

## Statements

* `exists_starProjection_ne_zero_of_isHilbertSum W hW hx`: in a Hilbert space that is the
  Hilbert sum of closed subspaces `W i`, a nonzero vector `x` has a nonzero orthogonal projection
  onto some `W i`.
* `exists_summand_starProjection_injective hG W hW hWinv P hP0 hPc hPinv hPirr`: let `G` be a
  connected reductive group over a number field and `R` the right regular representation of
  `G(𝔸)` on the canonical `L²([G])`. Let `W i` be closed `R`-invariant subspaces forming a Hilbert
  sum, and `P` a nonzero closed `R`-invariant subspace which is irreducible among closed invariant
  subspaces. Then for some `i` the orthogonal projection onto `W i` is injective on `P`.
* `starProjection_comp_intertwiner hG W hWinv P i hinj emb ρ j hj0 hjP hj`: if moreover a
  representation `ρ` of a group `H` maps by a nonzero linear map `j` into `P`, equivariantly
  through a homomorphism `emb : H → G(𝔸)`, and the projection onto `W i` is injective on `P`, then
  the composite of `j` with the projection onto `W i` is nonzero, has range in `W i` and is
  equivariant.

## Proofs

*Projection to a summand.* Let `e` be the isometry of the Hilbert sum with `ℓ²(I, W)`. The
`i`-th coordinate of `e x` is the projection of `x` onto `W i`: its inner product with `w ∈ W i`
is that of `x` with the single vector `lp.single i w` transported back by `e`. Its inner product
is also that of `x` with `w`, since the adjoint of the inclusion of `W i` is the projection. If all
projections vanish, `e x = 0`, so `x = 0`.

*Injectivity.* Choose `x ∈ P` nonzero and `i` with nonzero projection of `x` onto `W i`. The
intersection `K` of `P` with the kernel of this projection is closed. It is invariant, because the
projection onto an invariant closed subspace commutes with the unitary representation
(`RestrictionSplitCentre.starProjection_canonicalL2RightAction`). By irreducibility `K = 0` or
`K = P`; the second is excluded by `x`.

*Composite intertwiner.* If the composite vanished, injectivity on `P ⊇ range j` would give
`j = 0`. Its range lies in `W i` by definition of the projection. Its equivariance follows from
that of `j` and the commutation of the projection with the action.
