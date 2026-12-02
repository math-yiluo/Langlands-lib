# Fixed vectors of a representation induced along an injective homomorphism

Module `Langlands.WeilDeligne.InductionAlongFixedVectors`, namespace
`Langlands.FiniteRepresentation`.

`FiniteRepresentation.induceAlong ι hι A` (module `Langlands.WeilDeligne.InductionAlong`) induces
a finite-dimensional representation `A` of `H` along an injective homomorphism `ι : H →* G` whose
range has finite index: `A` is moved to the range `ι(H)` along the inverse of the corestriction
(`InductionAlong.rangeInverse`) and then induced, the induced space being Mathlib's coinduction
`Representation.coind ι(H).subtype`, the functions `F : G → A` with `F (s g) = s · F g` for
`s ∈ ι(H)`. This module computes the invariants of a normal subgroup.

## Statements

- `restrict_representation_apply`: `(restrict φ A).representation h = A.representation (φ h)`
  (true by definition).
- `fixedVectors_restrict_rangeInverse`: for a subgroup `N` of `G`, the vectors of `A` fixed by
  the elements of `ι(H) ∩ N` (acting through `rangeInverse`) are the vectors fixed by `ι⁻¹ N`.
- `finrank_fixedVectors_induceAlong`: for a normal subgroup `N` of `G`,

  `dim (Ind A)^N = [G : ι(H) N] · dim A^{ι⁻¹ N}`,

  with `ι(H) N` written `ι.range ⊔ N` and the index `Subgroup.index`. The group `G` need not be
  finite; the index is finite because `ι(H)` has finite index.

## Proof

`Langlands.InducedFixedVectors.fixedCoindEquiv` (module
`Langlands.LocalFactor.Ramification.InductionProof`), which needs no finiteness, identifies the
`N`-fixed coinduced functions with the functions from the right cosets of `ι(H) N` to the
vectors fixed by the preimage of `N` in `ι(H)`: an `N`-invariant equivariant function is
determined by its values at representatives of the double cosets `ι(H) \ G / N`, which are the
right cosets `(ι(H) N) \ G` of the subgroup `ι(H) N`, since `ι(H) g N = (ι(H) N) g` for normal
`N`. Inversion (`QuotientGroup.quotientRightRelEquivQuotientLeftRel`) puts the right cosets in
bijection with the left cosets `G / ι(H) N`; these form a finite set because `ι(H) N ⊇ ι(H)` has
finite index, so the dimension is the number of cosets, the index `[G : ι(H) N]`, times the
dimension of the fixed space. That fixed space is `A^{ι⁻¹ N}` by
`fixedVectors_restrict_rangeInverse`: an element `s` of `ι(H)` is `ι` of `rangeInverse s`
(`InductionAlong.apply_rangeInverse`), and `rangeInverse (ι h) = h`
(`InductionAlong.rangeInverse_apply`).

This is the case of Mackey's formula for the restriction of an induced representation to a
normal subgroup that concerns invariants; for finite `G` the Library has it as
`InducedFixedVectors.finrank_fixedVectors_coind`.

## Imports

`Langlands.WeilDeligne.InductionAlong` and `Langlands.LocalFactor.Ramification.InductionProof`.
Every declaration depends at most on `propext`, `Classical.choice` and `Quot.sound`.
