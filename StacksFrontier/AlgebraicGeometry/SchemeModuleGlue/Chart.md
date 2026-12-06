# Gluing module sheaves along chart overlaps

Module `StacksFrontier.AlgebraicGeometry.SchemeModuleGlue.Chart`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`ChartGlueData` gives charts mapping to a scheme, a module sheaf on each chart, and sectionwise linear comparison isomorphisms of their direct images over opens lying in overlaps. The comparisons commute with restriction and satisfy the gluing identities. Converting to local presheaf data (`ChartGlueData.toOModuleGlueData`) gives a glued module on the ambient scheme, `ChartGlueData.glued`.

For a chart that is an open immersion with image contained in its assigned open, `chartSectionEquiv` identifies sections of the restricted glued module with sections of the original chart module over each open. It transports the ambient section comparison through the section-ring isomorphism for the open immersion. Compatibility with restriction gives `chartIso`, the isomorphism of module sheaves on the chart.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SchemeModuleGlue/Chart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 17 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.SchemeModuleGlue.chartIso_hom_app`, `Stacks.AlgebraicGeometry.SchemeModuleGlue.chartIso_inv_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
