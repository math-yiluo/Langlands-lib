# Degree of locally free sheaves in dimension one

Module `StacksFrontier.AlgebraicGeometry.Variety.Curve.Degree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For X proper over a field k with topological Krull dimension at most one, `curveDegree` assigns to a finite locally free module E of given constant rank r the integer χ(E) − r·χ(𝒪_X), where χ is the alternating sum of the k-dimensions of the cohomology groups. `invertibleCurveDegree` assigns to an invertible L the integer χ(L) − χ(𝒪_X), without a local-freeness hypothesis. Both definitions write the alternating sums directly and need no coherence hypothesis; the dimension bound is an argument that the formula does not use.

`invertibleCurveDegree_eq_curveDegree` identifies the two at rank one when rank-one local freeness is supplied. `curveDegree_eq_eulerCharacteristic_sub` and `invertibleCurveDegree_eq_eulerCharacteristic_sub` rewrite the sums as differences of `eulerCharacteristic` when coherence of the module and of 𝒪_X is supplied; both hold by definition.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AYR](https://stacks.math.columbia.edu/tag/0AYR) | `curveDegree` | finite locally free case |
| [0BRX](https://stacks.math.columbia.edu/tag/0BRX) | `curveDegree` | the degree formula |
| [0AYR](https://stacks.math.columbia.edu/tag/0AYR) | `invertibleCurveDegree` | invertible case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Curve/Degree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
