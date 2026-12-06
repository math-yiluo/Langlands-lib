# A neighborhood of the component selected by a section

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.ChainInputs.ConnectedAlongSectionNeighbourhood`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Consider a morphism of schemes with a section, bundled as `D : ConnectedAlongSection`, and the locus `D.locus` made up of the connected component containing the section point in each fibre. `ConnectedAlongSection.locus_mem_nhdsSet_fiberComponent_of_specializes`: if that locus is locally constructible and stable under generalization, it is a neighborhood of the image of the selected component of any given fibre. At each point of that image, all generalizations belong to the locus, so the local constructibility criterion gives a neighborhood there. The two conditions on the locus are hypotheses of the theorem; neither is proved in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/ChainInputs/ConnectedAlongSectionNeighbourhood.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
