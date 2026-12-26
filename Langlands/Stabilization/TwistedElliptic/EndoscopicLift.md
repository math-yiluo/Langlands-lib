# Inverse and composite of geometric comparisons of pre-endoscopic indices

The module `EndoscopicTransport` defines, for two pre-endoscopic indices
`I J : PreIndex L`, the geometric comparisons `I.Related J w` of the quotient tori
by an isomorphism `w : I.T.Target ≃* J.T.Target`, following the geometric part
of Labesse, *Stable twisted trace formula: elliptic terms* (2004), Definition
IV.3.1, p. 517, and the lifts `I.Lift J w` of such a comparison to the tori of the
three-term complexes. This module shows that both notions are stable under
inversion and composition. These are the formal steps behind the compatibility
of the transport of the pre-endoscopic complex with inverses and composites.

## Points

`WeylPoints.atGeom_comp'` in [EndoscopicWeylPoints](EndoscopicWeylPoints.md) and
`atGeom_id` give functoriality of `atGeom` on geometric points. Composition of
isomorphisms acts by `InnerFormTransport.geomIso_trans`. For the inverse map see
`InnerFormCochain.geomIso_symm_apply` in [InnerFormCochain](InnerFormCochain.md).
Here `geomIso_apply_symm` and `geomIso_symm_apply` give both cancellation identities.

## Comparisons

`conjHom w` is conjugation `r ↦ w ∘ r ∘ w⁻¹` from the automorphisms of the first
quotient torus to those of the second. If `w` matches the endoscopic root and
coroot pairs through an isomorphism `e` of geometric tori
(`MatchesRoots`), then `w` carries the reflection of a pair `p` to the reflection
of the pair `(e⁻¹ ≫ p.1, p.2 ≫ e)`; hence `MatchesRoots.conj_mem` shows that
conjugation by `w` maps the endoscopic Weyl group of the first index into that of
the second. `atGeom_inv` identifies the evaluation of `e⁻¹` with `w⁻¹`.
`MatchesRoots.symm` and `MatchesRoots.trans` use `e⁻¹` and the composite of the two
isomorphisms.

For the Galois discrepancy `w σ_I w⁻¹ σ_J⁻¹`, `discrepancy_symm` writes the
discrepancy of `w⁻¹` as the conjugate by `w⁻¹` of the inverse discrepancy of
`w`, and `discrepancy_trans` writes the discrepancy of a composite `v ∘ w` as the
product, in `MulAut`, of the conjugate by `v` of the discrepancy of `w` and the
discrepancy of `v`.
With `conj_mem` these give `Related.symm` and `Related.trans`; the conjugating
elements are `x⁻¹` and `y x`, as in `EndoscopicTorus.Carries.symm` and
`EndoscopicTorus.Carries.trans`.

## Lifts

`Lift.symm` inverts a lift: the conjugating element is `x⁻¹` and the four
isomorphisms of tori over the algebraic closure are inverted. `Lift.trans`
composes a lift of `w` with a lift of `v` to a lift of `v ∘ w`
(`w.trans v`), with conjugating element `y x` and the composite isomorphisms.
Each of the five compatibilities of `Lift` (with the ambient conjugation, the
conorm, the covering torus, the pre-endoscopic torus and the quotient `V`)
follows from those of the given lifts.
