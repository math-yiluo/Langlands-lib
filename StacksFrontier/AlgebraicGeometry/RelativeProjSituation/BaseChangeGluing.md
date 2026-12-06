# Relative Proj commutes with base change

Module `StacksFrontier.AlgebraicGeometry.RelativeProjSituation.BaseChangeGluing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `g : S′ → S` be a morphism between the bases of relative Proj situations `s′, s`, and let `Φ : g^*𝒜 → 𝒜′` be a unital graded algebra morphism that is an isomorphism in every nonnegative degree. The morphism `relativeProjBaseChange` goes from the relative Proj of s′ to that of s. The theorem `isPullback_relativeProjBaseChange` shows that, with the structure maps to S′ and S, it exhibits the former as the pullback of the latter along g.

`BaseChangeIndex` consists of pairs of affine opens `(W′, W)` with `W′ ⊆ g⁻¹W`, ordered componentwise. The images of the corresponding charts are inverse images of W′ (`opensRange_relativeProjChart`); the affine neighbourhood basis yields a smaller pair through each point in an overlap, giving a locally directed cover. On each chart the comparison `chartBaseChangeHom` is the Proj of the section map followed by inclusion into the target relative Proj. The restriction identities in both opens give compatible chart maps, which glue. The local pullback squares paste with the target's chart square and yield the claimed square by checking on the cover of S′ by the opens W′. The module docstring also announces the comparison isomorphism with the fibre product and its two projection identities; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjSituation/BaseChangeGluing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 27 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.RelativeProj.Situation.relativeProjBaseChangeIso`, `Stacks.RelativeProj.Situation.relativeProjBaseChangeIso_hom_fst`, `Stacks.RelativeProj.Situation.relativeProjBaseChangeIso_hom_snd`, `Stacks.RelativeProj.Situation.relativeProjBaseChange_comp_relativeProjToBase`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
