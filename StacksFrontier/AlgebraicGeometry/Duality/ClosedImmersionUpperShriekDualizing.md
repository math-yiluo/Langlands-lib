# Global lower bound for a dualizing complex

Module `StacksFrontier.AlgebraicGeometry.Duality.ClosedImmersionUpperShriekDualizing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.Duality.isBoundedBelow_of_isDualizingComplex` proves that a dualizing complex K on a quasi-compact locally Noetherian scheme is cohomologically bounded below, for a chosen derived-category model. On each affine open, K is the associated sheaf of a bounded ring-theoretic dualizing complex. Exact restriction and sheafification carry its cohomological vanishing to that open. A finite affine subcover gives a common lower bound, and vanishing of a sheaf is local on that cover.

The module docstring's main statement, that i^! of a dualizing complex along a closed immersion into a quasi-compact locally Noetherian scheme is dualizing, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/ClosedImmersionUpperShriekDualizing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Duality.ClosedImmersionRestriction.isDualizingComplex_rightAdjoint_of_compactSpace`, `Stacks.Duality.ClosedImmersionRestriction.isDualizingComplex_upperShriek_of_isClosedImmersion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
