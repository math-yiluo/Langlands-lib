# An admissible blowup flattening a module

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.ModuleFlatteningBlowup`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S be quasi-compact quasi-separated, let X be quasi-compact with f : X → S locally of finite presentation, and let F be finite-type quasi-coherent. Suppose U ⊆ S is quasi-compact and the restriction of F to f⁻¹U is finitely presented and flat over U. The theorem `exists_flatteningCentre_supportSet_eq_compl` obtains a finite-presentation centre whose support is exactly S ∖ U and whose blowup makes the strict transform flat. It first blows up a finite-type ideal sheaf cutting out S ∖ U, flattens the strict transform over that blowup by the Raynaud–Gruson induction fed with the Tag 0811 input, and amalgamates the two centres into one (Tags 080B and 080I).

The tagged `exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf_of_affineCharts` additionally shows that the blowup is U-admissible and that the strict transform is finitely presented (Tag 0815). The complement of the exceptional divisor is exactly the inverse image of U and is scheme-theoretically dense. This open is also retrocompact, so finite presentation over it and flatness give finite presentation everywhere by the criterion of Tag 081N, using that the strict transform is of finite type. No properness assumption on the original f is imposed.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0815](https://stacks.math.columbia.edu/tag/0815) | `exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf_of_affineCharts` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/ModuleFlatteningBlowup.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
