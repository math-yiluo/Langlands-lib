# The standard opens cover the Proj of the Segre product

Module `StacksFrontier.AlgebraicGeometry.SegreEmbedding.SegreCharts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`genSub` is the element xᵢyⱼ of the Segre ring, in degree one for the common-degree grading. A homogeneous element of positive degree is a linear combination of monomials, each a nonempty product of these generators, so it lies in the ideal they generate (`mem_span_genSub_of_mem_grading`). Hence that ideal contains the irrelevant ideal (`irrelevant_le_span_genSub`), and the standard opens D₊(xᵢyⱼ) cover the Proj (`iSup_basicOpen_genSub_eq_top`). The module docstring also announces that each D₊(xᵢyⱼ) is an affine open, the spectrum of the degree-zero homogeneous localization at xᵢyⱼ, and an affine open cover built from them; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SegreEmbedding/SegreCharts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 9 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.SegreCharts.affineOpenCoverGenSub`, `Stacks.AlgebraicGeometry.SegreCharts.basicOpenGenSubIsoSpec`, `Stacks.AlgebraicGeometry.SegreCharts.isAffineOpen_basicOpen_genSub`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
