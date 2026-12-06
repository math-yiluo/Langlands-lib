# The depth-two bound for a normal local domain

Module `StacksFrontier.AlgebraicGeometry.Properties.NormalDepthTwo`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`two_le_depth_of_isIntegrallyClosed` proves that an integrally closed Noetherian local domain of Krull dimension at least two has depth at least two at its maximal ideal. The proof uses the Serre S₂ inequality, bounding depth below by the minimum of two and the dimension. The dimension hypothesis makes that minimum two, and the depth of the ring as a module agrees with the depth used along the maximal ideal.

The module docstring also announces the same bound for stalks of a locally Noetherian normal scheme at points of codimension at least two; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/NormalDepthTwo.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.two_le_depth_stalk_of_two_le_coheight`, `AlgebraicGeometry.two_le_depth_stalk_of_two_le_ringKrullDim`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
