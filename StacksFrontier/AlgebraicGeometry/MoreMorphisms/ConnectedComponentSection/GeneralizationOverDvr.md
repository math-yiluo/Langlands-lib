# Generalization of a sectioned component over a discrete valuation ring

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.GeneralizationOverDvr`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Consider a flat morphism of finite presentation with a section over a discrete valuation ring. The theorem `mem_locus_of_specializes_over_dvr` takes x in the reduced closed fibre and in the connected component selected by the section. A point x′ of the generic fibre specializing to x belongs to the corresponding generic component.

The proof takes the connected component of the closed section point inside the complement of the other components of the closed fibre; it is a connected open containing x, open because the source is a Noetherian space (`isOpen_connectedComponentIn_of_noetherianSpace`). The point x′ belongs to that open because it generalizes x. In such an open the generic fibre is connected by Tag 055J, and the generic section point also lies there, so every point of the open over the generic point lies in the locus (`mem_locus_of_mem_connected_open`, which needs flatness and a reduced closed fibre but not finite presentation). The hypotheses are reducedness of the closed fibre and the stipulated points in the closed and generic fibres.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/GeneralizationOverDvr.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
