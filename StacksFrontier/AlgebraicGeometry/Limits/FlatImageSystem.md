# Models and stage images in a Noetherian limit situation

Module `StacksFrontier.AlgebraicGeometry.Limits.FlatImageSystem`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The proposition `HasFinitePresentationModels` asks that a finitely presented scheme over a cofiltered limit of quasi-compact quasi-separated schemes with affine transitions come by base change from a finitely presented stage object. It is a modelling condition, not a flatness assertion.

Given a good diagram for a quasi-compact map and a stage above its index in a finally small system, `GoodDiagram.ofStage` replaces its model by the scheme-theoretic image at that stage. The map from the original scheme into the pullback of the new model remains a closed immersion. Given a good diagram for Y and a finitely presented `Z → W` over the model W of Y, together with an isomorphism `X ≅ Y ×_W Z` over Y, `GoodDiagram.ofModel` makes a good diagram for X over the limit. The pullback identity `isPullback_induced_baseChange` carries the defining closed immersion across the induced comparison square.

The flatness and cartesian-square results of Tag 0CNT and the other constructions announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/FlatImageSystem.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 32 declarations of the source file 4 are kept. The 28 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
