# Directed inverse systems of Noetherian schemes

Module `StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.NoetherianSystem`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The structure `AlgebraicGeometry.LimitNoetherianSituation` packages an inverse system of Noetherian schemes with affine transitions and a chosen limit. The index is a nonempty directed preorder, and the functor is on its opposite, so a larger index maps to a smaller one.

The structure records a cone and its limit proof as data. `LimitNoetherianSituation.limitScheme` abbreviates the vertex of that cone. The index universe is independent of the scheme universe, and `IsNoetherian` on the stages includes quasi-compactness and local Noetherianity.

This is the setup of Tag 0CNM.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0CNM](https://stacks.math.columbia.edu/tag/0CNM) | `LimitNoetherianSituation` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/NoetherianSystem.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
