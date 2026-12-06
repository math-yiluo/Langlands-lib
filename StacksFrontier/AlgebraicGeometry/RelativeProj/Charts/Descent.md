# Gluing relative Proj along affine base opens

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.Charts.Descent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any inclusion of affine base opens, `isOpenImmersion_projInclusionMap` shows that the induced map of projective spectra is an open immersion (Tag 01NO), and `opensRange_projInclusionMap` that its image is the inverse image of the smaller base open under the chart's structure morphism `chartToBase` to the base. The argument covers the chart over the smaller open W by the charts over the standard opens D(g) of the larger open W′ contained in W, where the standard-open case applies, and proves injectivity from the fact that two points with the same image lie over the same point of the base. The transition maps compose (`projInclusionMap_comp`) and are compatible with the maps to the base (`projInclusionMap_comp_projInclusionToOpen`, `projInclusionMap_comp_chartToBase`).

`chartData` supplies the open-immersion and image conditions required to glue the charts, giving `relativeProj` and its morphism to the base. The chart over every affine open W is the part of `relativeProj` over W, by a cartesian square (`relativeProjChart_isPullback`), and the charts `relativeProjChart` commute with transitions (`relativeProjChart_transition`). The module docstring also lists, as a separate result, that the square formed by a transition map and the two chart structure morphisms is cartesian; that statement is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01NQ](https://stacks.math.columbia.edu/tag/01NQ) | `relativeProj` |  |
| [01NQ](https://stacks.math.columbia.edu/tag/01NQ) | `relativeProjToBase` |  |
| [01NQ](https://stacks.math.columbia.edu/tag/01NQ) | `relativeProjChart` |  |
| [01NQ](https://stacks.math.columbia.edu/tag/01NQ) | `relativeProjChart_isPullback` |  |
| [01NQ](https://stacks.math.columbia.edu/tag/01NQ) | `relativeProjChart_transition` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 3.1.2 | `relativeProj` |  |
| EGA | II 8.3.1 | `relativeProj` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/Charts/Descent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 25 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.RelativeProj.Situation.projInclusion_isPullback`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
