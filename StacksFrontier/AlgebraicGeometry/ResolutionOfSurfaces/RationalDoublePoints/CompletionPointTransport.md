# Transport of blowup points under completion and ring isomorphisms

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.CompletionPointTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Noetherian local ring A, base changing its maximal-ideal blowup to the maximal-ideal completion of A gives the blowup of the maximal ideal of that completion (`exists_isPullback_blowUp_adicCompletion`, using faithful flatness of the completion). A point over the closed point on either blowup can therefore be matched to one on the other blowup with an isomorphic completed local ring (`exists_blowUp_adicCompletion_point_of_blowUp`, `exists_blowUp_point_of_blowUp_adicCompletion`; the closed points correspond by `specMapAdicCompletion_closedPoint`). These results concern the completed stalks, not an isomorphism of the original stalks under base change.

Separately, `exists_blowUp_point_of_ringEquiv`: an isomorphism of local rings, with no Noetherian hypothesis, induces transport of points over the closed point of the maximal-ideal blowup with isomorphic uncompleted stalks.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/CompletionPointTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
