# Affine chart intersections and cohomological dimension of projective space

Module `StacksFrontier.AlgebraicGeometry.ProjectiveCohomology.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A finite intersection of standard opens of Proj equals the basic open of the product of the corresponding elements. For the variable opens of Proj R[T₀,…,Tₙ], a nonempty finite intersection is affine because the product is homogeneous of positive degree (`isAffineOpen_iInf_basicOpen_X`).

For `projectiveSpaceOverRing`, the charts are inverse images of the integral coordinate opens. Their cover and affineness, including affineness of nonempty finite intersections, follow using the affine projection to the integral model. The file also proves separatedness of projective space over a separated base.

`isZero_Hgroup_of_lt` gives `H^q(ℙⁿ_R, F) = 0` for q > n and F quasi-coherent (Tag 01YS, clause 2). The finite affine cover has n+1 members and the absolute diagonal is affine by separatedness, giving the bound by the finite-affine-cover theorem. No Noetherian hypothesis is needed. This is a degree bound, not a calculation of the cohomology of twists.

The module docstring also announces that the Čech complex of the standard cover computes the cohomology of projective space; that comparison is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01YS](https://stacks.math.columbia.edu/tag/01YS) | `isZero_Hgroup_of_lt` | clause (2), vanishing above the dimension |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.3.3 | `biInf_basicOpen_eq_basicOpen_prod` | more general |
| EGA | II 2.3.3 | `iInf_basicOpen_eq_basicOpen_prod` | more general |
| EGA | III 2.2.2 | `isZero_Hgroup_of_lt` | (ii), P^n case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 13 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveCohomology.chartAtUniverse`, `Stacks.ProjectiveCohomology.iSup_chartAtUniverse_eq_top`, `Stacks.ProjectiveCohomology.isAffineOpen_iInf_chartAtUniverse`, `Stacks.ProjectiveCohomology.isIso_cechCohomologyToCohomology_chart`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
