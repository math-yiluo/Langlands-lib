# Image transitions in a good diagram

Module `StacksFrontier.AlgebraicGeometry.LimitMorphismAt.ImageSystem`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a `LimitNoetherianSituation` over a nonempty directed preorder in any universe, fix a good diagram G of a morphism from X to the limit, with model W over the stage of index i. In `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram`, `stageTarget` is the base change of W along the transition to a later stage; such a stage is an object of `Over (op G.index)`. `imageSystem_map_imageι` says that a transition of the image system followed by the closed inclusion of the image at the target stage equals the closed inclusion at the source stage followed by the transition of base changes. `imageCone_π_app_imageι` says that a cone leg followed by the closed inclusion is the stage map from X, by the factorization through the scheme-theoretic image. The commuting square of stage maps, the scheme-theoretic density of X in each stage and the separatedness of the stages, announced in the module docstring, are not in this file. The file cites Stacks Project Tag 0CNQ for the image system and Tag 01R8 (4) for the density statement.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitMorphismAt/ImageSystem.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.isSchemeTheoreticallyDominant_π`, `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.isSeparated_imageι_comp_fst`, `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.stageMap_square`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
