# Properness and base change of H-projective morphisms

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : X ⟶ S`, `AlgebraicGeometry.IsProjectiveMorphism` means that f factors over S through a closed immersion `X ↪ ℙⁿ_S` for some n. `IsLocallyProjectiveMorphism` requires the base change to each member of some open cover of S to have such a factorization.

`isProper_projectiveSpaceOver` gives properness of `ℙⁿ_S ⟶ S`. The theorem `isProper_of_isProjectiveMorphism` composes it with the closed immersion, which is finite and hence proper. `isProper_of_isLocallyProjectiveMorphism` uses that properness is Zariski-local on the target.

For `T ⟶ S`, `projectiveSpaceOverBaseChangeIso` identifies `ℙⁿ_S ×_S T` with `ℙⁿ_T`; `projectiveSpaceOverBaseChangeIso_hom_over` identifies their structure maps to T. Pulling back the closed immersion and applying this isomorphism proves `IsProjectiveMorphism.baseChange`.

Here the projective-space condition is **H-projectivity** (Tag 01W8, clause 2), not the projective-bundle definition in clause 1. The module docstring also announces stability under composition, a cancellation result and the implication from H-projective to locally H-projective; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01W8](https://stacks.math.columbia.edu/tag/01W8) | `IsProjectiveMorphism` | H-projective |
| [01WF](https://stacks.math.columbia.edu/tag/01WF) | `IsProjectiveMorphism.baseChange` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Proper/Projective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 9 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.IsProjectiveMorphism.comp`, `AlgebraicGeometry.IsProjectiveMorphism.isLocallyProjectiveMorphism`, `AlgebraicGeometry.IsProjectiveMorphism.of_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
