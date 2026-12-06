# Proper models over stage images

Module `StacksFrontier.AlgebraicGeometry.Limits.ProperImageSystemModels`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a Noetherian limit situation, let Y be quasi-compact, quasi-separated and locally of finite type over the limit, with a good diagram. The lemma `exists_isProper_model_imageSystem` models a proper, finitely presented `X → Y` by a proper finitely presented object over a stage image, assuming `LimitDescent.HasFinitePresentationModels` for cofiltered diagrams in the scheme universe. The proof passes to a tail of the image system, whose projections are scheme-theoretically dominant, replaces it by a `u`-small subsystem with the same limit, takes a finitely presented model there, makes it separated at a later stage (Tag 01ZQ) and then proper (Tag 081F). The isomorphism is over Y after pullback from the stage. Three auxiliary statements serve these descents: `overPullback_map_terminal_iff` reads a property of a base-changed structure morphism off the base-changed object, `prop_of_overIso` moves a property along an isomorphism of over objects, and `overPullbackObj_shiftIso` compares the pullbacks to the limit of a model and of its base change along a transition.

The theorem `eventually_isProper_morphismAt_of_exists_factorisation` applies to a descended map `X → Y` between two such objects when the index is finally small and the map factors through a closed immersion into a proper finitely presented Y-scheme. Descend that proper intermediate model, then compare with the chosen descent; beyond a common stage its maps are proper. This theorem assumes the factorization but uses a proven finite-presentation modelling theorem. The inhabitation of that factorization hypothesis, and the resulting unconditional statement over a locally Noetherian target, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/ProperImageSystemModels.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 10 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.LimitNoetherianSituation.eventually_isProper_morphismAt_of_isLocallyNoetherian`, `AlgebraicGeometry.LimitNoetherianSituation.exists_factorisation_of_finitePresentation`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
