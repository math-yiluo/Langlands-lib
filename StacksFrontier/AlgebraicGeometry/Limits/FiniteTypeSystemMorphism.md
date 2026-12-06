# Existence and eventual uniqueness of descended morphisms

Module `StacksFrontier.AlgebraicGeometry.Limits.FiniteTypeSystemMorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S be the limit of a nonempty directed inverse system of Noetherian schemes with affine transition maps, and `p_X : X → S`, `p_Y : Y → S` have good diagrams `G_X, G_Y`, with their systems of scheme-theoretic images. If `p_X, p_Y` are quasi-compact, quasi-separated, and locally of finite type, and `f : X → Y` is over S, `AlgebraicGeometry.LimitNoetherianSituation.exists_morphismAt` gives a `MorphismAt` realizing f on some common tail after both model stages.

For two realizations of the same f on a given common tail, `eventually_eq_morphismAt` says that all their component maps agree on a sufficiently late tail. This uniqueness theorem has no explicit finiteness assumptions on `p_X, p_Y`; the source properties used in the proof follow from `G_X`. Both proofs use `GoodDiagram.isLimit_imageCone` to discharge the source limit hypothesis in the conditional descent results. No smallness hypothesis relates the index universe to the scheme universe.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0CNR](https://stacks.math.columbia.edu/tag/0CNR) | `exists_morphismAt` | existence |
| [0CNR](https://stacks.math.columbia.edu/tag/0CNR) | `eventually_eq_morphismAt` | eventual uniqueness |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/FiniteTypeSystemMorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
