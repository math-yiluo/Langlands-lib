# Invertible modules under pullback of ringed spaces

Module `StacksFrontier.AlgebraicGeometry.PullbackInvertible.RingedSpace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of ringed spaces f, `isInvertible_modulePullback` proves that pulling back an invertible module sheaf gives an invertible module sheaf. A tensor inverse pulls back to a tensor inverse because pullback commutes with tensor product and preserves the unit. `algebraicGeometryIsInvertible_modulePullback` transfers the same result across the identification of two formulations of the invertibility predicate.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B8L](https://stacks.math.columbia.edu/tag/0B8L) | `isInvertible_modulePullback` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PullbackInvertible/RingedSpace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
