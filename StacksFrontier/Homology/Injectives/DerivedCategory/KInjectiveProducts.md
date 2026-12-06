# Products of K-injective representatives

Module `StacksFrontier.Homology.Injectives.DerivedCategory.KInjectiveProducts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a Grothendieck abelian category (`IsGrothendieckAbelian.{w} A`) with a derived category, and `K : I → CochainComplex A ℤ` a family indexed by `I : Type w`. `productFanInDerivedCategory K` is the fan with vertex `Q(∏ᵢ Kᵢ)`, the image of the termwise product, and legs the images of its projections. `isLimit_productFanInDerivedCategory`: if every `Kᵢ` is K-injective, this fan is a product (Tag 07D9).

Homotopies into the product are assembled degreewise from the component homotopies, so the product is K-injective and the homotopy quotient preserves its product property. Localization from the homotopy category to the derived category is bijective on maps into a K-injective target, so the product property passes to `D(A)`. There is no assertion that `Q` preserves products of arbitrary complexes.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07D9](https://stacks.math.columbia.edu/tag/07D9) | `isLimit_productFanInDerivedCategory` | termwise products of K-injective complexes |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Injectives/DerivedCategory/KInjectiveProducts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
