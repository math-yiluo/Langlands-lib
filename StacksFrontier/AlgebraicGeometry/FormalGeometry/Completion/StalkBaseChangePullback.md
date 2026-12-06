# Completed stalk comparison in a pullback over a completed local base

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.StalkBaseChangePullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A ring equivalence between local rings carries maximal ideal to maximal ideal; `exists_adicCompletion_ringEquiv_of_ringEquiv` extends it to a ring equivalence of their completions commuting with the completion maps.

Let A be a local ring with finitely generated maximal ideal and let Y be presented as a pullback of X over Spec A along Spec Â → Spec A. For y in Y with image x in X over the closed point of Spec A, `exists_adicCompletion_ringEquiv_stalkMap_of_isPullback` gives an equivalence between the maximal-ideal completions of 𝒪_{X,x} and 𝒪_{Y,y}, compatible with the stalk map. It transports the canonical pullback comparison across the chosen pullback isomorphism and the stalk isomorphisms from equal points.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/StalkBaseChangePullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
