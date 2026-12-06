# Recognizing a limit on compatible open covers

Module `StacksFrontier.AlgebraicGeometry.Limits.FiniteTypeApproximation.CompatibleOpens`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a diagram `D : J ⥤ Scheme`, a compatible family of opens Vⱼ of D(j) satisfies D(u)⁻¹(Vₖ) = Vⱼ for every u : j → k. `compatibleOpensDiagram` restricts the diagram to these opens, and `compatibleOpensCone` restricts a cone to an open of its vertex that is the common preimage of the stage opens. If J is cofiltered, `preimage_compatibleOpens_eq` shows the preimage in a cone is independent of stage, by comparing at a common source.

For cofiltered J, `isLimitOfCompatibleOpensCover` applies to a collection of such families, closed under pairwise intersections and covering at a chosen stage. Assume every restricted cone of the proposed limit is limiting. Pulling the cover back to any test cone gives local lifts; the lift over the family representing each intersection forces the two lifts there to agree. They glue, and uniqueness is checked on the same cover using the uniqueness of the local lifts. Thus the original cone is limiting.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/FiniteTypeApproximation/CompatibleOpens.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
