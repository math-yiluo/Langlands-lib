# Gluing pullback squares from two open pieces

Module `StacksFrontier.AlgebraicGeometry.LimitDescentGlueing.GlueingAux3`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let π : S ⟶ T and f : X ⟶ S, and let opens A and B cover X, each exhibited by a cartesian square as the base change along π of a scheme over T. Suppose opens VA and VB of the two models have inverse images equal to the overlap, are identified by an isomorphism φ, and receive a map from A ⊓ B compatible with both presentations. Suppose a scheme Y over T is supplied with open immersions of the two models over T that agree on VA through φ, cover Y, and meet exactly in the image of VA. Then `AlgebraicGeometry.isPullback_of_glueData` glues the two comparison maps to a map g : X ⟶ Y making X the pullback of Y along π, with g restricting on A and B to the given composites. The proof identifies the inverse images of the two opens of Y with the original cover and checks the pullback on those opens. The gluing object is a hypothesis, not a construction here. The file cites Stacks Project Tag 01ZM.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitDescentGlueing/GlueingAux3.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
