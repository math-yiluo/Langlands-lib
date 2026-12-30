# Jordan decomposition of rational points over a field of characteristic zero

The field in `exists_rational_jordan` can lie in any universe. The scalar extension lemmas take the extension field in the same universe, as for the algebraic closure used in the descent.

This module proves `exists_rational_jordan`: let `F` be a field of characteristic zero, `K`
its algebraic closure `AlgebraicClosure F` and `G` a connected reductive group over `F`. Every
rational point `g` of `G` is `s * u` with `s`, `u` rational and commuting, `u` unipotent
(`IsUnipotentSection u`) and `s` geometrically semisimple: its image
`rationalExtend F K G s` in `G(K)` satisfies `IsSemisimpleSection`.

This is the rationality of the Jordan decomposition over a perfect field (A. Borel, *Linear
algebraic groups*, 2nd ed., GTM 126, Theorem I.4.4 and §AG.11). The proof takes the
decomposition over `K` and descends it by Galois invariance and uniqueness.

## Lemmas

- `isSemisimple_toLin'_map`: over a perfect field `F`, a semisimple matrix stays semisimple
  under every ring homomorphism `f : F →+* L` to a field. Its minimal polynomial is squarefree,
  hence separable, so its image under `f` is separable, hence squarefree, and it annihilates
  the image matrix (`Module.End.isSemisimple_of_squarefree_aeval_eq_zero`).
- `isClosedSubgroup_baseChange_rep`: the scalar extension of a closed embedding
  `ρ : G → GL_n` is a closed embedding (`IsClosedSubgroup.baseChange`,
  `GeneralLinear.baseChangeIso`).
- `rationalConjugate_rationalExtend'`: the image of a rational point in `G(L)` is fixed by
  every `F`-automorphism `σ` of `L` acting on coefficients (`GaloisPoint.conjugate_extend`).

## The proof of `exists_rational_jordan`

Take a closed embedding `ρ : G → GL_n` (`affineLinearEmbeddingStatement`) and its scalar
extension `ρK`, which is injective on `G(K)`. The base change of `G` to `K` is connected
reductive (`connectedReductiveFieldExtensionStatement`), so
`exists_semisimple_mul_unipotent_point` decomposes the image of `g` in `G(K)` as `s' u'`.

For `σ` in `Gal(K/F)`, `ρK` turns coefficient conjugation into entrywise application of `σ`
(`RealCompactForm.rationalMatrix_baseChange_conjugate`). So `σ(s') σ(u')` is again a
decomposition of the image of `g`, with `ρK(σ s')` semisimple (`isSemisimple_toLin'_map`) and
`ρK(σ u')` unipotent. `semisimple_unipotent_unique_of_injective` gives `σ(s') = s'` and
`σ(u') = u'`. `TorusTransporter.exists_rationalExtend_of_fixed` then gives rational points
`s`, `u` with images `s'`, `u'`. The extension map `G(F) → G(K)` is injective
(`GaloisPoint.extend_injective`), so `s u = g` and `s u = u s`. The matrix `ρ(u)` becomes
`ρK(u')` after the injective map `F → K` on entries
(`RealCompactForm.rationalMatrix_baseChange_extend`), so `ρ(u) - 1` is nilpotent, and
`isUnipotentSection_of_isClosedSubgroup` makes `u` unipotent.
