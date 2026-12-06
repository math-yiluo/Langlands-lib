# Approximating a morphism by arrows of finite type over the integers

Module `StacksFrontier.AlgebraicGeometry.LimitFPObjectDescent.Approximation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the namespace `AlgebraicGeometry.LimitFPObjectDescent`, `exists_isLimit_finiteType_arrow` presents any morphism f : X ⟶ S between quasi-compact quasi-separated schemes as the limit of a directed inverse system of arrows of schemes, indexed in the scheme universe. The sources and targets of the arrows are locally of finite type and quasi-compact over the terminal scheme, the transition maps are affine on both sides, and the vertex of the limit cone is isomorphic to f in the arrow category. The statement concerns absolute finite type of the two endpoints, not finite type of f.

`FiniteTypeSchemeApproximation X` bundles a directed inverse system with projections from X, a limit proof, affine transitions and such stages. `finiteTypeSchemeApproximation` builds one for quasi-compact quasi-separated X from `finiteTypeApproximationOfScheme`, the relative finite-type approximation at the empty open subscheme. `finiteTypeStage_compact_qs` and `finiteTypeStage_locallyFinitePresentation` record that such stages are quasi-compact and quasi-separated, and locally of finite presentation over the integers.

For a limit over a cofiltered diagram of quasi-compact quasi-separated schemes with affine transitions, `exists_factor_from_limit` factors a morphism from the limit into a scheme locally of finite presentation over the integers through a stage. `exists_stage_equal_of_equal_on_limit`, which needs only quasi-compact stages, makes two morphisms from a stage into a scheme locally of finite type over the integers equal at a later stage when they agree on the limit.

Given approximations A of X and B of S, a `CompatibleStageMap` is a morphism from a stage of A to a stage of B compatible with f and the projections. Such maps exist over every stage of B (`compatibleStageMap_exists`) and any two have a common refinement (`compatibleStageMap_commonRefinement`), so refinement makes `CompatibleStageIndex` a nonempty directed preorder. `compatibleStageDiagram` is the resulting system of arrows. The projections `compatibleSourceProjection` and `compatibleTargetProjection` to the two index categories are initial, so the limits of the source and target stages are unchanged, and the cone of arrows is limiting because its two component cones are.

The file presents `finiteTypeSchemeApproximation` as Stacks Project Tag 01ZA, obtained from Tag 07RN at the empty open, and the factorization and eventual-equality steps as Tag 01ZC.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0GS1](https://stacks.math.columbia.edu/tag/0GS1) | `exists_isLimit_finiteType_arrow` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitFPObjectDescent/Approximation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
