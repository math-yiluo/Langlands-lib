# Isomorphisms descend to a stage

Module `StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Isomorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S be the limit of an essentially small cofiltered diagram of schemes with affine transitions. Fix a quasi-compact quasi-separated stage S₀ and a map between quasi-compact quasi-separated schemes over S₀, locally of finite presentation. `AlgebraicGeometry.exists_isIso_baseChange_of_isIso_limitBaseChange` proves that if the limit base change is invertible, then it is invertible after base change along some transition to S₀. First descend the closed-immersion property. At this later stage, the inverse over the limit gives a section, which descends using finite presentation. A monomorphism with a section is invertible, and compatibility of direct and iterated base change gives the desired stage.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [081E](https://stacks.math.columbia.edu/tag/081E) | `exists_isIso_baseChange_of_isIso_limitBaseChange` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/Isomorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
