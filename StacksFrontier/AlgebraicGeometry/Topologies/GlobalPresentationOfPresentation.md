# Global presentations from ordinary sheaf presentations

Module `StacksFrontier.AlgebraicGeometry.Topologies.GlobalPresentationOfPresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings on a site with sheafification of abelian presheaves in the ring universe and `WEqualsLocallyBijective`, `HasGlobalPresentation.of_presentation_of_preservesColimits` turns a Mathlib presentation into a global presentation of the same module. Here the module sections are in the ring universe, and preservation of colimits of that size by the lift to the presentation universe is an explicit hypothesis.

The proof lifts the cokernel diagram of free module sheaves and transports each free coproduct along the bijection to its universe-lifted index set. The result specifies a diagram by its coproduct and cokernel universal properties.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Topologies/GlobalPresentationOfPresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
