# The canonical morphism to the section-ring Proj

Module `StacksFrontier.AlgebraicGeometry.SectionRingProjMorphism.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let L be invertible, `R = ⨁_{n ≥ 0} Γ(X, L ^⊗ n)`, and U the union `nvUnion` of the nonvanishing opens `X_a` for homogeneous a of positive degree. The map `projHom` from U to `Proj R` glues the section-ratio morphisms on the opens `X_a`, using their equality on pairwise intersections. The lemma `homOfLE_projHom` recovers the chart morphism on `X_a`, and `projHom_preimage_projBasicOpen` identifies the inverse image of `D₊(a)` with `X_a` inside U.

If `U = X`, `projHomOfCovers` gives the map on all of X, with the same preimage formula. Ampleness provides this covering condition, yielding `projHomOfIsAmple`. The construction on U need not start with ample L, and the morphism is not asserted to be an immersion here. The module docstring also announces the preimage formula read as an open of X through the inclusion of U; that form is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01PZ](https://stacks.math.columbia.edu/tag/01PZ) | `projHom` |  |
| [01PZ](https://stacks.math.columbia.edu/tag/01PZ) | `homOfLE_projHom` | the restriction to a nonvanishing open is the chart |
| [01PZ](https://stacks.math.columbia.edu/tag/01PZ) | `projHom_preimage_projBasicOpen` | the preimage of a basic open |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionRingProjMorphism/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 20 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SectionRingProjMorphism.image_projHom_preimage_projBasicOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
