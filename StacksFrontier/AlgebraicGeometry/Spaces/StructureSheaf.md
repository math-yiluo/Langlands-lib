# The structure sheaf on étale charts

Module `StacksFrontier.AlgebraicGeometry.Spaces.StructureSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a presheaf F on the big fppf site over S, `AlgebraicGeometry.Space.structurePresheaf` assigns to each étale chart U → F the ring Γ(U, 𝒪_U) of global regular functions; a morphism of charts acts by pullback. The instances `isEtaleChart_isClosedUnderLimitsOfShape_walkingCospan` and `SmallEtale.instHasPullbacks` show that the chart category has pullbacks, computed in the scheme charts of F (the inclusion creates them and `toOver` preserves them), using the cancellation and composition properties of étale charts.

`SmallEtale.isContinuous_toScheme`: the functor to schemes is continuous for the small étale topology and the fpqc topology, because chart coverings map to fpqc coverings (`precoverage_le_comap_fpqcTopology`); continuity is obtained from `Stacks.Sites.isContinuous_toGrothendieck_of_le_comap`, which needs only an inequality of precoverages and preservation of fibre products. Hence global functions, an fpqc sheaf on schemes, give a sheaf of types on the chart category (`isSheaf_globalSections`), and `Stacks.Sites.isSheaf_commRingCat_of_isSheaf_forget` lifts this to `structurePresheaf_isSheaf'`, a sheaf of commutative rings, for arbitrary F. `structureSheaf'` packages it; `structureSheaf` (Tag 03G7) is the same sheaf with an algebraicity hypothesis on F that is not used. `structureSheaf'_obj` and `structureSheaf_obj` identify the underlying presheaf.

The module docstring also announces a pushout formula for fibre products of affine charts, a form of the sheaf property with an algebraicity hypothesis, and results on restriction of global sections to a surjective chart, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03G7](https://stacks.math.columbia.edu/tag/03G7) | `structureSheaf` | the structure sheaf of an algebraic space |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Spaces/StructureSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 16 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Space.SmallEtale.instPreservesPullbacksToSchemes`, `AlgebraicGeometry.Space.SmallEtale.isPushout_structurePresheaf_map_of_isPullback`, `AlgebraicGeometry.Space.exists_surjective_etale_chart_injective_sections`, `AlgebraicGeometry.Space.injective_sections_apply_of_presheafSurjective`, `AlgebraicGeometry.Space.structurePresheaf_isSheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
