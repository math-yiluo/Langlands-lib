# Recursion for transforms in the stalks of point blowups

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.FormalArcs.PointBlowupsExtra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`PointBlowupSequence.stalkImage_zero` identifies the transform of an initial local function at stage zero with that function itself. `PointBlowupSequence.stalkImage_succ` obtains the transform at the next stage by applying the stalk map of the transition morphism to the previous transform. The equality of the image of the next centre with the previous centre supplies the transport between the two stalk indexings.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/FormalArcs/PointBlowupsExtra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
