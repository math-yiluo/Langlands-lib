# Projective Chow modifications for proper morphisms

Module `StacksFrontier.AlgebraicGeometry.ProperCoherentImage.ChowProjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Projectivity here is `IsProjectiveMorphism` (H-projective): a closed immersion into some ℙⁿ_S over S.

- `isProjectiveMorphism_of_isImmersion_projectiveSpaceOver`: if g : Y → S is proper and factors as an immersion i : Y → ℙⁿ_S followed by the structure morphism, then g is H-projective. The immersion is proper since ℙⁿ_S → S is separated, hence a closed immersion.
- `exists_isProjectiveMorphism_of_hasChowModificationIsoOnDenseOpen`: for proper f : X → S satisfying `HasChowModificationIsoOnDenseOpen f` (the conclusion of Chow's lemma), there are a proper surjective π : Y → X and a dense open U ⊆ X with `π ∣_ U` an isomorphism and both π and π ≫ f H-projective. For π ≫ f this is the first item; for π it is the first item over X, at the lift of (i, π) to ℙⁿ_X ≅ ℙⁿ_S ×_S X.
- `exists_isProjectiveMorphism_chowModification_of_isAffine`: the same for S affine and Noetherian, with the hypothesis supplied by `hasChowModificationIsoOnDenseOpen_of_isAffine`.
- `isNoetherian_of_isAffine_of_isLocallyNoetherian`: an affine locally Noetherian scheme is Noetherian.
- `ProperCoherentImage.exists_isProjectiveMorphism_chowModification_subscheme`: for f proper with S affine and locally Noetherian and any closed immersion j : Z → X, the previous result for j ≫ f gives such a modification π : Y → Z with π and π ≫ j ≫ f H-projective. Z need not be integral.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 5.5.3 | `isProjectiveMorphism_of_isImmersion_projectiveSpaceOver` | (ii), special case |
| SGA | 4½ Arcata 3.4.3 | `exists_isProjectiveMorphism_chowModification_subscheme` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperCoherentImage/ChowProjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
