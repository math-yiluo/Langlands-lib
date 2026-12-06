# Right derived functors and Milnor limits

Module `StacksFrontier.Homology.Injectives.DerivedCategory.DerivedLimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an inverse system `X : ℕᵒᵖ ⥤ C` in a pretriangulated category, a derived-limit triangle for `K` is a distinguished triangle `K → ∏ Xₙ → ∏ Xₙ → K[1]` whose first map is a given `p` and whose second map has components `πₙ − πₙ₊₁ ≫ X(n ≤ n+1)`.

## Main results

- `isDerivedLimit_map_of_preservesProduct`: if `G : C ⥤ D` is a triangulated functor between pretriangulated categories that preserves the product `∏ Xₙ`, and `∏ G(Xₙ)` exists, then `G` carries a derived-limit triangle for `K` with first map `p` to one for `G K` with first map `G.map p ≫ piComparison G _`. The proof maps the triangle by `G` and transports the difference map along the product comparison isomorphism.

In the rest of the file `A` is a Grothendieck abelian category, `B` an abelian category with products indexed by `ℕ` that are exact, `F : A ⥤ B` an additive functor preserving products indexed by `ℕ`, and `RF : DerivedCategory A ⥤ DerivedCategory B` a right derived functor of `F` (with `α` and the `IsRightDerivedFunctor` property).

- `rightDerivedFunctor_isTriangulated`: `RF`, with its induced commutation with shifts, is triangulated; this needs neither the hypotheses on products nor that `F` preserves them. A distinguished triangle is completed inside the K-injective complexes, where the unit of the derived functor is an isomorphism.
- `isLimitQMapFanPiOfIsKInjective`: for a family of K-injective complexes the image in the derived category of their termwise product is a product; `isLimitFanMkULiftDown` reindexes a limit fan from `ULift ℕ` to `ℕ`.
- `preservesLimit_discrete_Q_of_isKInjective` and `preservesLimit_discrete_of_isRightDerivedFunctor`: `RF` preserves products indexed by `ℕ`, by computing them on K-injective resolutions, where `F` preserves the termwise products.
- `isDerivedLimit_map_rightDerivedFunctor` (Tag 08U1): for a derived-limit triangle for `K` in `DerivedCategory A`, the product `∏ RF(Xₙ)` exists and there is a derived-limit triangle for `RF K` with first map `RF.map p ≫ piComparison RF _`. It combines the results above.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08U1](https://stacks.math.columbia.edu/tag/08U1) | `isDerivedLimit_map_rightDerivedFunctor` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Injectives/DerivedCategory/DerivedLimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 10 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Injectives.isDerivedLimit_map_rightAdjoint`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
