# Graded section-ring base change and restriction

Module `StacksFrontier.AlgebraicGeometry.RelativeProjSituation.BaseChangeFunctorial`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `g : S′ → S` be a morphism between the bases of two relative Proj situations and `Φ : g^*𝒜 → 𝒜′` a unital graded algebra morphism. For opens `W′ ⊆ g⁻¹W`, let `b_(W, W′)` denote `gradedBaseChange`. The identities are:

- `gradedBaseChange_comp_gradedRestrict`: for `W₁ ⊆ W₂` and `W′ ⊆ g⁻¹W₁`, `b_(W₁, W′) ∘ res_(W₂, W₁) = b_(W₂, W′)`.
- `gradedRestrict_comp_gradedBaseChange`: for `W′₁ ⊆ W′₂ ⊆ g⁻¹W`, `res_(W′₂, W′₁) ∘ b_(W, W′₂) = b_(W, W′₁)`.

The identities hold on homogeneous sections by compatibility of section pullback with shrinking each open and by naturality of the maps in each degree of `Φ` (`pieceSectionHom_target_le`, `pieceSectionHom_source_le`). Direct-sum induction extends them to the section rings (`sectionRingBaseChange_sectionRingRestrict`, `sectionRingRestrict_sectionRingBaseChange`). The opens need not be affine, and `Φ` need not be an isomorphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjSituation/BaseChangeFunctorial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
