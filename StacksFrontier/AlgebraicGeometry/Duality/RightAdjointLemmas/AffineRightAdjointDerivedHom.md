# Derived Hom description of an affine pushforward's right adjoint

Module `StacksFrontier.AlgebraicGeometry.Duality.RightAdjointLemmas.AffineRightAdjointDerivedHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring map φ : R ⟶ S, write f = Spec φ : Spec S ⟶ Spec R. `derivedTilde_comp_rightAdjoint_derivedQuasicoherentPushforwardIsoDerivedHom` shows that a supplied right adjoint a to Rf_* on derived categories with quasi-coherent cohomology corresponds to RHom_R(S, −) under derived sheafification: there is an isomorphism (−)~ ∘ RHom_R(S, −) ≅ a ∘ (−)~ of functors out of D(R). Here RHom_R(S, −) is `Dualizing.AnyModel.derivedHom`, landing in D(S), and everything is at the locally small models.

`derivedTilde_comp_rightAdjointIsoDerivedHom` first handles a supplied adjunction P ⊣ a on the sheaf side and a comparison of P with derived restriction of scalars, assuming that the comparison functor into D_QCoh is an equivalence on Spec R and on Spec S. It makes derived sheafification an equivalence on both sides and transports the adjunction between restriction of scalars and RHom_R(S, −) across them. The specialization discharges these hypotheses with the affine comparison for Rf_* and the equivalence of the comparison functors. The conclusion is existence of a natural isomorphism for any supplied right adjoint; this file does not construct the adjunction on the sheaf side.

The module docstring also announces that construction of the right adjoint, the unconditional form of Tag 0A9F, and the computation of Tag 0A9G for the affine line over a field; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A9F](https://stacks.math.columbia.edu/tag/0A9F) | `derivedTilde_comp_rightAdjoint_derivedQuasicoherentPushforwardIsoDerivedHom` | the right adjoint is derived Hom; the general form, which takes the adjunction adjP for an arbitrary right adjoint a of Rf_* as data |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/AffineRightAdjointDerivedHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 2 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
