# Descent of admissible blowups from a local completion

Module `StacksFrontier.AlgebraicGeometry.Blowup.AdmissibleCompletionDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a Noetherian local ring and `B` its completion at the maximal ideal. The theorem `exists_isAdmissibleBlowup_isPullback_completion` (Tag 0AFK) starts with a blowup `Y ⟶ Spec B` admissible relative to the punctured spectrum of `B`. It constructs a blowup `X ⟶ Spec A` admissible relative to the punctured spectrum of `A`, and a map `Y ⟶ X` making the square over `Spec B ⟶ Spec A` cartesian.

The centre upstairs corresponds to an ideal `K` of `B` supported at the closed point, so it contains a power of the maximal ideal. Modulo that power, completion induces an isomorphism; accordingly `K` is the extension of its contraction to `A`. The contracted ideal also contains the corresponding power, so its blowup is admissible. Flatness of the Noetherian completion supplies the base-change property of blowups, which gives the required square after identifying the pullback centre with the original one. This is a descent result at the punctured spectrum, not descent of arbitrary blowups from arbitrary completions.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AFK](https://stacks.math.columbia.edu/tag/0AFK) | `exists_isAdmissibleBlowup_isPullback_completion` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/AdmissibleCompletionDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
