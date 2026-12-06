# K-injective complexes under right adjoints and products

Module `StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An adjunction between additive functors induces the degreewise adjunction on homological complexes (`Adjunction.stacksMapHomologicalComplex`). For additive functors v ⊣ u between abelian categories, if v sends acyclic cochain complexes to acyclic ones then the degreewise u sends K-injective complexes to K-injective complexes (`CochainComplex.isKInjective_mapHomologicalComplex`). A map f from an acyclic complex M into u(I) transposes to a map g from the acyclic complex v(M) into I, which is null-homotopic; f is the unit at M followed by u(g), and u(g) is null-homotopic because u acts on homotopy categories. An exact functor preserves acyclicity (`HomologicalComplex.Acyclic.map`), so exactness of v suffices (`isKInjective_mapHomologicalComplex_of_exact`).

For a family indexed by a type in the lowest universe, assume that its degreewise products and product complex exist. Componentwise null-homotopies into the family assemble into a null-homotopy into its product, showing that products of K-injective complexes are K-injective (`product_homotopyZero_of_componentwise`, `product_mathlib_isKInjective`). The product complex also gives a product in the homotopy category (`productHomotopyIsLimit`). If the factors are K-injective, localization is bijective on maps into the factors and into the product, so `product_repr_derived` shows, for every complex K, that `derivedHomComparison`, which composes maps Q(K) ⟶ Q(∏ Xₜ) in D(A) with the projections, is a bijection onto families of maps Q(K) ⟶ Q(Xₜ). Its statement is the comparison on maps, not a bundled derived-category limit.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08BJ](https://stacks.math.columbia.edu/tag/08BJ) | `isKInjective_mapHomologicalComplex_of_exact` |  |
| [0BK6](https://stacks.math.columbia.edu/tag/0BK6) | `productHomotopyIsLimit` |  |
| [0BK6](https://stacks.math.columbia.edu/tag/0BK6) | `product_repr_derived` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/KInjective/AdjointAndProducts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 10 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Injectives.KInjectiveProduct.productComplex_degreewise`, `Stacks.Injectives.KInjectiveProduct.product_isKInjective`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Adjunction.mapHomologicalComplex` is `CategoryTheory.Adjunction.stacksMapHomologicalComplex` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
