# Pullback of invertible module sheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackInvertible.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f : X → Y of ringed spaces in `RingedSpace.{u, u}` (sections in the universe of the space) and an 𝒪_Y-module sheaf L invertible in the sense of `Stacks.SheafOfModules.IsInvertible`, the instance `Stacks.RingedSpace.modulePullback_isInvertible` (Tag 0B8L) shows that f*L is invertible. Choose a tensor inverse N for L. The comparisons for pullback of tensor products and of the unit give f*L ⊗ f*N ≅ f*(L ⊗ N) ≅ f*𝒪_Y ≅ 𝒪_X. Thus f*N is a tensor inverse. The unit comparison uses finality of the functor on opens.

`modulePullback_isInvertible_algebraicGeometry` states the same for the library's other invertibility predicate, `AlgebraicGeometry.SheafOfModules.IsInvertible`, by passing through the first; it is not registered as an instance.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B8L](https://stacks.math.columbia.edu/tag/0B8L) | `modulePullback_isInvertible` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackInvertible/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
