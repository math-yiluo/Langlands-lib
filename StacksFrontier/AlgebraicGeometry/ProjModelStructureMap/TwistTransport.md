# Comparing twists under the isomorphism of projective models

Module `StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.TwistTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The twist on the base-change model of projective space is the pullback of the twist on the integral model. `pullbackProjModelIsoHomProjectiveTwistingSheafIso` therefore identifies its pullback to polynomial Proj over S with the pullback of that integral twist along the coefficient morphism. The proof uses composition of pullbacks and the projection identity of the comparison isomorphism.

If that last pullback is isomorphic to the polynomial twist of the same degree, `nonempty_projectiveTwistingSheaf_iso_pullback_projModelIso_inv` identifies the twist on the base-change model with pullback of the polynomial twist along the inverse isomorphism. The proof uses `projModelIso_inv_comp_projModelMap`, the projection identity read through the inverse. The hypothesis, comparing the pulled-back integral twist with the polynomial twist, is not proved in this file; `HasPolyTwistTransport` names it for every degree at once.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjModelStructureMap/TwistTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
