# Stalks of pulled-back modules

Module `StacksFrontier.AlgebraicGeometry.ModuleSkyscraper.PullbackStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a continuous map f from X to Y with a sheaf-of-rings map φ from O on Y to the pushforward of O on X, the module stalk of a pullback is computed by extension of scalars. The comparison is natural in the sheaf being pulled back.

`Stacks.ModuleSkyscraper.stalkRingMap` is the map from the stalk ring at f(x) to the stalk ring at x induced by φ. It takes the germ of a section to the germ of its image on the inverse-image open. `pushforwardSkyscraperIso` identifies the pushforward of a module skyscraper at x with the skyscraper at f(x) whose value has scalars restricted along this map.

`pullbackStalkIsoOfAdjunction` identifies taking the stalk at x after pullback with taking the stalk at f(x) and then applying a functor L. The explicit input `adjL` makes L left adjoint to restriction of scalars along the stalk ring map. In the commutative case this describes the usual tensor-product formula when extension of scalars is chosen for L. `ringedSpacePullbackStalkIso` specializes the comparison to morphisms of ringed spaces with the same adjunction input.

The direct-image comparison uses identical functions on each open, with scalar compatibility supplied by the germ formula. The stalk comparison is obtained by passing to the left adjoints using the skyscraper and pullback adjunctions.

Everything is stated in one universe `u`: the spaces are in `TopCat.{u}`, the sheaves of rings take values in `RingCat.{u}`, the stalk modules are in `ModuleCat.{u}`, and the ringed-space version takes both spaces in `RingedSpace.{u, u}`.

References include Tag 009A, Tag 0098, and Tag 01CD.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ModuleSkyscraper/PullbackStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
