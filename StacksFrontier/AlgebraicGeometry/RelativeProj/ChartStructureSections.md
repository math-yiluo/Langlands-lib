# Section rings on relative Proj charts

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.ChartStructureSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open immersion of schemes, the map on sections over an open of the target contained in its image is an isomorphism (`AlgebraicGeometry.Scheme.Hom.isIso_app_of_le_opensRange`): the preimage open is identified with the given open. Applied to the chart of a relative Proj over an affine open W of the base, `chartSectionsIso` identifies functions on an open contained in the chart image with functions on its inverse image in the chart. The file records the inverse identities (`chartSectionsIso_hom_inv_apply`, `chartSectionsIso_inv_hom_apply`), injectivity of pullback on such sections (`injective_app_relativeProjChart`), and compatibility of the chart's map on sections with restriction to smaller opens (`map_chartSectionsIso_hom`). The module docstring also announces a formula for the forward map and the compatibility of the inverse with restriction as separate lemmas; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/ChartStructureSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 6 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.RelativeProj.Situation.chartSectionsIso_hom`, `Stacks.RelativeProj.Situation.chartSectionsIso_inv_map`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
