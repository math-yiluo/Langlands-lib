# Pullback of graded section rings

Module `StacksFrontier.AlgebraicGeometry.RelativeProjSituation.SectionRingBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For relative Proj situations over `S, S′`, let `g : S′ → S`, let `Φ : g^*𝒜 → 𝒜′` be a unital graded algebra morphism, and take opens `W′ ⊆ g⁻¹W`. The map `pieceSectionHom` in degree `n ≥ 0` pulls a section over W back to W′ and then applies `Φ_n`. The definition uses the unit of the pullback–pushforward adjunction followed by restriction.

The identities `pieceSectionHom_mul` and `pieceSectionHom_one` follow from functoriality of pullback for homogeneous products and the unit, restriction, and the corresponding laws for `Φ`. The direct sum of these additive maps defines `sectionRingBaseChange`: preservation of products reduces to pairs of homogeneous summands by biadditivity. The map preserves degrees, giving `gradedBaseChange`. No affineness or invertibility of `Φ` is needed; the construction of the section map does not assert an extension-of-scalars isomorphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjSituation/SectionRingBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
