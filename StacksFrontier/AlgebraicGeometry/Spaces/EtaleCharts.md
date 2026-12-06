# Composing an étale site morphism with an étale chart

Module `StacksFrontier.AlgebraicGeometry.Spaces.EtaleCharts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A property of scheme morphisms stable under base change retains that stability when tested on the underlying schemes of the big fppf slice site (`AlgebraicGeometry.Space.inverseImage_isStableUnderBaseChange`). For a morphism of site objects, the corresponding Yoneda map has the representable presheaf property exactly when the underlying scheme morphism has it (`presheaf_yoneda_map_iff`, and `presheaf_yoneda_map_etale_iff` for étale morphisms). In particular, by `etale_comp_of_scheme`, an étale site morphism followed by a representable étale chart of any presheaf is again a representable étale chart; the proof composes the two in the relative calculus of representable properties.

The module docstring also announces comparison of two charts, descent of étaleness along a surjective étale morphism and lifting of surjective étale charts, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03EC](https://stacks.math.columbia.edu/tag/03EC) | `etale_comp_of_scheme` | composition |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Spaces/EtaleCharts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 5 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Space.etale_isStableUnderComposition`, `AlgebraicGeometry.Space.etale_of_comp_surjective_etale`, `AlgebraicGeometry.Space.etale_of_etale_charts`, `AlgebraicGeometry.Space.exists_surjective_etale_presentation_lift`, `AlgebraicGeometry.Space.inverseImage_isStableUnderComposition`, `AlgebraicGeometry.Space.presheaf_etale_id`, `AlgebraicGeometry.Space.prop_preimage_of_presheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
