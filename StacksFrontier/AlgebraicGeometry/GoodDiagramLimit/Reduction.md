# Limits of stage images from detection of kernels

Module `StacksFrontier.AlgebraicGeometry.GoodDiagramLimit.Reduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S be the limit of a Noetherian inverse system, W of finite type over a stage Sᵢ, and X a closed subscheme of the base change `S ×_{Sᵢ} W`, as in `GoodDiagram`. The cone `stageConeIsLimit` exhibits this base change as the limit of `Sⱼ ×_{Sᵢ} W` over stages j mapping to i. The stagewise scheme-theoretic images embed in these stages by `imageSystemι`. Their ideal sheaves are the kernels of the maps from X to the stages.

The condition `KerDetectedOnStages` says that if a map into the ambient limit kills the stage kernel at every stage, its kernel contains the ideal of the closed immersion `induced` from X. Under that hypothesis `isLimit_imageCone_of_kerDetected` exhibits X as the limit of the stage images. A cone over the images first lifts to the ambient limit; the kernel condition factors this lift through X, and uniqueness follows from the closed immersion being monic and from uniqueness of maps into the ambient limit. Only this implication is proved: the converse and the equivalence announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodDiagramLimit/Reduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 29 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.coneOfKer`, `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.coneOfKerπ`, `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.coneOfKerπ_comp_imageSystemι`, `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.imageCone_π_app_eq`, `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.kerDetectedOnStages_of_isLimit`, `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.nonempty_isLimit_imageCone_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
