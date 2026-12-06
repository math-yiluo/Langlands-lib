# Gluing Proj charts from graded sections

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjChartFullGradedGluing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For graded sections ψ in the powers of an invertible module, `glued` maps the union of the nonvanishing opens of positive-degree images to Proj A. The local maps commute with open restriction by `lift_res`, because the corresponding section ratios do. The overlap identity `comp_chartToProj_eq` says that the charts of f over V and of g over V′ agree after composing with morphisms S ⟶ V and S ⟶ V′ that agree in T: both factor through V ⊓ V′, where the charts agree by `chartToProj_eq`, proved through the chart of the product fg. The gluing is characterized by its restrictions (`eq_glued_of_homOfLE_eq`).

For any homogeneous g of positive degree, `preimage_basicOpen_glued` identifies the inverse image of D₊(g) with the nonvanishing open of ψ(g), inside the covering open. On a chart of a degree-e denominator f, the basic-open test is the fraction g^e/f^(deg g); positive powers preserve the nonvanishing locus. The union of these opens need not be the whole source scheme. The docstring's reading of this as an equality of opens of T and its characterisation of the glued map by preimages and sections are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjChartFullGradedGluing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 22 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjChartFullGraded.GradedSections.eq_glued_of_appLE_eq`, `Stacks.AlgebraicGeometry.ProjChartFullGraded.GradedSections.iSup_preimage_nonvanishingOpenAt_eq_top`, `Stacks.AlgebraicGeometry.ProjChartFullGraded.GradedSections.image_preimage_basicOpen_glued`, `Stacks.AlgebraicGeometry.ProjChartFullGraded.eq_of_appLE_eq`, `Stacks.AlgebraicGeometry.ProjChartFullGraded.eq_of_appLE_eq_on_away`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
