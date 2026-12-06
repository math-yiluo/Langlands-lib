# Locality and the underived projection formula for affine morphisms

Module `StacksFrontier.AlgebraicGeometry.Duality.ProjectionFormulaLocal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

All declarations are in the namespace `Stacks.AlgebraicGeometry.ProjectionFormula`. For h : T → S, let G : T.Modules and H : S.Modules. Over an open V ⊆ S, `restrictSourceIso` and `restrictTargetIso` identify the restrictions to V of the two sides of the projection formula with the corresponding sides for h ∣_ V : h⁻¹V → V and the restricted modules. The theorem `projectionFormulaMap_restrict` says that, conjugated by these identifications, the restriction of `projectionFormulaMap h G H` is `projectionFormulaMap (h ∣_ V)` of the restricted modules. The proof uses `projectionFormulaMap_unique`: the lemmas `restrictSourceIso_hom_restrictUnit_unit_tmul`, `restrictTargetIso_hom_restrictUnit_unit_tmul`, `restrictSourceIso_inv_unit_tmul`, `projectionFormulaMap_restrict_unit_tmul`, `projectionFormulaMap_restrict_app` and `projectionFormulaMap_restrict_hom_app` compute both maps on sheafification images of pure tensors of local sections, using the restriction comparisons for tensor, pullback and pushforward.

Now assume `[IsAffineHom h]` and that G and H are quasi-coherent (explicit hypotheses). For each affine open V of S, the affine-base formula and `isIso_of_isIso_conj` give invertibility of the restricted map (`isIso_projectionFormulaMap_restrict`). Detection of isomorphisms on the affine opens then proves `isIso_projectionFormulaMap` (Tag 0FZE). The definition `projectionFormulaIsoOfQuasicoherent` packages the canonical map as the isomorphism h_*G ⊗ H ≅ h_*(G ⊗ h^*H).

The compatibility with restriction does not itself assume affineness or quasi-coherence. This is an underived projection formula.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FZE](https://stacks.math.columbia.edu/tag/0FZE) | `isIso_projectionFormulaMap` | the canonical map h_*G ⊗ H ⟶ h_*(G ⊗ h^*H) is an isomorphism for affine h and quasi-coherent G, H |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/ProjectionFormulaLocal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
