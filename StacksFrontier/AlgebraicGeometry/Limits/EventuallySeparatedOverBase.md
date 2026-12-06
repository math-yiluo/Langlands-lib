# Eventual separatedness over a fixed base

Module `StacksFrontier.AlgebraicGeometry.Limits.EventuallySeparatedOverBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let a directed inverse system with affine transitions have a chosen limit, and let its stages carry compatible maps to a fixed quasi-separated base S. The theorem `eventually_isSeparated_app` says that if the limit map to S is separated, the stage maps are separated beyond one index (Tag 01ZH). The limit situation carries quasi-compact quasi-separated stages and the index is essentially small in the scheme universe.

The proof first treats a cofiltered thin index category in the scheme universe (`exists_isSeparated_app_stage`). Affine opens of S around the images of the points of one stage pull back to quasi-compact opens of that stage. The inverse image of each in the limit is separated over an affine open, hence a separated scheme (`Scheme.IsSeparated.of_isSeparated`), and the absolute descent of separatedness (Tag 086Q) gives a stage where its inverse image is a separated scheme. Quasi-compactness of the stage leaves finitely many opens, whose stages are merged into one; a morphism whose source is covered by inverse images that are separated schemes is separated, by `isSeparated_of_isSeparated_source` and locality at the target. `eventually_isSeparated_app` passes to a small model of the index and composes with the affine transition morphisms to get separatedness at every later stage.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01ZH](https://stacks.math.columbia.edu/tag/01ZH) | `eventually_isSeparated_app` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/EventuallySeparatedOverBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
