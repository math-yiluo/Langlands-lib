# Unipotent lifts along homomorphisms with central kernel

The field in `existsUnique_unipotent_lift` can lie in any universe, with the algebraic closure taken in the same universe.

This module proves `existsUnique_unipotent_lift`: let `F` be a field of characteristic zero
and `q : G ⟶ A` a homomorphism of connected reductive groups over `F` that is surjective and
locally of finite presentation, with central kernel (`IsCentral (kernelι q)`). Every
unipotent rational point `v` of `A` is `q(u)` for exactly one unipotent rational point `u` of
`G`.

Classically: the unipotent elements of `G` and of `A` correspond, because a central element
is semisimple and the Jordan decomposition is unique; rationality follows from uniqueness by
Galois descent.

## Over an algebraically closed field `k` of characteristic zero

- `isSemisimpleSection_one`: the identity point is semisimple (any field).
- `isSemisimpleSection_of_mem_center`: a central rational point `z` of a connected reductive
  group is semisimple. The centre lies in the centralizer of a maximal torus `j`
  (`center_le_torusCentralizer`), which is `j` itself (`maximalTorusCentralizer`), so
  `z = t ≫ j.hom.hom` and `isSemisimpleSection_of_isMaximalTorus` applies.
- `unipotent_eq_of_map_eq`: if unipotent `u₁`, `u₂` have the same image under `q` with
  central kernel, then `z = u₁⁻¹ u₂` lies in the kernel, hence in the centre
  (`isCentral_kernelι_iff`). So `z u₁ = u₁ z = 1 u₂` are two Jordan decompositions of `u₂`
  (`z` semisimple, `u₁` unipotent; `1` semisimple, `u₂` unipotent), and
  `semisimple_unipotent_unique` gives `u₁ = u₂`.
- `exists_unipotent_lift`: if `q` is surjective and locally of finite type, a unipotent `v`
  lifts to a unipotent point. Lift `v` to any rational point `g` (`rationalPointLift`) and
  write `g = s u` (`exists_semisimple_mul_unipotent_point`). Then `q(s) q(u) = v = 1 v` are two
  Jordan decompositions in `A`, so `q(u) = v`.

## Over a field `F` of characteristic zero

Write `K = AlgebraicClosure F`.

- `isUnipotentSection_rationalExtend` and `isUnipotentSection_of_rationalExtend`: a rational
  point is unipotent exactly when its image in `G(K)` is. For a closed embedding `ρ`, the
  matrix of the image is `ρ(u)` with entries mapped to `K`
  (`RealCompactForm.rationalMatrix_baseChange_extend`), and the entry map is injective;
  `isUnipotentSection_of_isClosedSubgroup` passes from one closed embedding to all
  representations.
- `isUnipotentSection_rationalConjugate`: conjugating the coefficients of a unipotent point of
  `G(K)` by `σ ∈ Gal(K/F)` gives a unipotent point
  (`RealCompactForm.rationalMatrix_baseChange_conjugate`).

## The proof of `existsUnique_unipotent_lift`

The base change `qK` of `q` to `K` is again surjective, locally of finite presentation, and
has central kernel (`IsCentral.baseChange`, `kernelBaseChangeIso`). `exists_unipotent_lift`
lifts the image of `v` to a unipotent `u'` in `G(K)`. For `σ ∈ Gal(K/F)`, `σ(u')` is
unipotent with `qK(σ u') = σ(qK u') = σ(v) = qK(u')` (`rationalConjugate_naturality`,
`rationalConjugate_rationalExtend'`), so `unipotent_eq_of_map_eq` gives `σ(u') = u'`.
`TorusTransporter.exists_rationalExtend_of_fixed` gives a rational `u` with image `u'`. It is
unipotent, and `q(u) = v` after the injective extension map `A(F) → A(K)`
(`GaloisPointComparison.rationalExtend_map`, `GaloisPoint.extend_injective`). Any other
unipotent `u₂` with `q(u₂) = v` has image in `G(K)` equal to `u'` by
`unipotent_eq_of_map_eq`, so `u₂ = u` by injectivity of the extension map on `G`.
