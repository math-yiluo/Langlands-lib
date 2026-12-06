# Products and coproducts in a Grothendieck derived category

Module `StacksFrontier.Homology.Injectives.DerivedCategory.ProductsAndCoproducts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a Grothendieck abelian category (`IsGrothendieckAbelian.{w} A`) with a derived category `D(A)`.

- `derivedCategoryQ_preservesCoproducts`: the localization functor `Q : C(A) ⥤ D(A)` preserves coproducts indexed by any `I : Type w`, so the termwise direct sum of a family of complexes represents its direct sum in `D(A)`. The proof factors `Q` through the homotopy category, where the termwise direct sum is a coproduct, and tests the universal property in `D(A)` against K-injective complexes, on which `Qh` is bijective on morphisms; these exist because `A` is Grothendieck abelian.
- `hasCoproducts_derivedCategory`: `D(A)` has coproducts indexed in `Type w`; each object is replaced by `Q` of a representing complex and the previous result applies.
- `hasProducts_derivedCategory`: `D(A)` has products indexed in `Type w`. The representatives are first replaced by their K-injective resolutions, whose termwise product represents the product (`isLimit_productFanInDerivedCategory`). Termwise products of arbitrary representatives are not used.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07D9](https://stacks.math.columbia.edu/tag/07D9) | `derivedCategoryQ_preservesCoproducts` | direct_sums_termwise |
| [07D9](https://stacks.math.columbia.edu/tag/07D9) | `hasCoproducts_derivedCategory` | direct_sums_exist |
| [07D9](https://stacks.math.columbia.edu/tag/07D9) | `hasProducts_derivedCategory` | products_exist |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Injectives/DerivedCategory/ProductsAndCoproducts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
