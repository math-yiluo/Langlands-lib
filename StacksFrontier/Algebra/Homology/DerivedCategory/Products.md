# Exact products in the derived category

Module `StacksFrontier.Algebra.Homology.DerivedCategory.Products`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be an abelian category with a chosen derived category and exact `I`-indexed products. In `Stacks.DerivedProducts`, `hasProductsOfShape_derivedCategory` constructs `I`-indexed products in `D(A)`. For representing complexes `K i`, `isLimit_productFanInDerivedCategory` identifies their product with the localization of the termwise product complex, with projections induced from those of complexes. For any degree `p`, `isIso_piComparison_homologyFunctor` shows that the canonical map Hᵖ(∏ᵢ Xᵢ) → ∏ᵢ Hᵖ(Xᵢ) is invertible; that statement takes the product instance on `D(A)` as input.

Homotopies into a product are assembled from the component homotopies, so the quotient to the homotopy category preserves these products. Exactness makes cohomology of complexes commute with products, hence quasi-isomorphisms are stable under products. The localization `Qh` of the homotopy category then preserves products by `localizationPreservesProductsOfShape_of_leftCalculusOfFractions`, which uses a left calculus of fractions and its discrete-diagram counterpart. Together with essential surjectivity this gives existence in `D(A)`, and yields the cohomology comparison. The index type is not required to be countable.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07KC](https://stacks.math.columbia.edu/tag/07KC) | `hasProductsOfShape_derivedCategory` | (1) |
| [07KC](https://stacks.math.columbia.edu/tag/07KC) | `isLimit_productFanInDerivedCategory` | (2) |
| [07KC](https://stacks.math.columbia.edu/tag/07KC) | `isIso_piComparison_homologyFunctor` | (3) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 18.3.3 | `piComparison_naturality` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/Products.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
