# Recovering a scheme as the limit of its finite-stage images

Module `StacksFrontier.AlgebraicGeometry.Limits.ImageSystemLimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a cofiltered limit with affine transition maps and projections `π_i`, `le_iSup_comap_map_of_isLimit` shows that each ideal sheaf on the limit lies below the supremum of the pullbacks of its contracted ideals at all stages. On inverse images of affine opens, the section rings form a filtered colimit. A section of the ideal descends to a section at some stage, lies in the contracted ideal there, and returns in its extension to the limit.

For a quasi-separated finite-type `f : X → S` over a limit-Noetherian situation with nonempty directed preorder, and a good diagram G, `GoodDiagram.isLimit_imageCone` gives the canonical limit of its system of scheme-theoretic images as X. Apply the preceding bound to the kernel ideal of the good diagram's closed immersion into the limit of the stage models. Its images are the kernels of the stage maps, so morphisms factoring through every stage image kill that kernel and factor through X.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0CNQ](https://stacks.math.columbia.edu/tag/0CNQ) | `isLimit_imageCone` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/ImageSystemLimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
