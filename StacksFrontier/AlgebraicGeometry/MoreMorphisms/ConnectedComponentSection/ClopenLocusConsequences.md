# Constructibility, neighborhoods and openness of the selected-component locus

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.ClopenLocusConsequences`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Assuming the geometric-connectedness spreading property `GeometricallyConnectedAfterShrinking` (the conclusion of Tag 055G), the union of connected components containing the section in each fibre of a morphism of finite presentation (locally of finite presentation, quasi-compact and quasi-separated) is locally constructible: `AlgebraicGeometry.ConnectedAlongSection.isLocallyConstructible_locus_of_geometricallyConnected`, Tag 055P. This uses the clopen description after shrinking along closures of base points, which `clopenLocusAfterShrinking_of_geometricallyConnected` supplies. If the locus is additionally stable under generalization, local constructibility gives a neighborhood of every selected fibre component (`locus_mem_nhdsSet_fiberComponent_of_specializes'`, Tag 055Q) and hence openness of their union (`isOpen_locus_of_specializes`, Tag 055R). Stability under generalization is assumed, not established by these results.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/ClopenLocusConsequences.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
