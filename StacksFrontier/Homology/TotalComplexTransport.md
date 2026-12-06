# Transporting total complexes through additive functors

Module `StacksFrontier.Homology.TotalComplexTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive functor `Φ : D ⥤ D'` between preadditive categories and a bicomplex `K` with both totalizations available, `mapBicomplex Φ K` applies `Φ` termwise, and `totalMap` maps `Tot(Φ K) ⟶ Φ(Tot K)` by coproduct descent from the images of the summand inclusions (`totalMapf` in each degree, characterised by `ι_totalMapf`). Compatibility with the horizontal and vertical differentials (`d₁_totalMapf`, `d₂_totalMapf`) gives the chain-map equation `d_totalMapf`, since `Φ` is additive and respects the signs. `totalIso` makes this an isomorphism if `Φ` preserves each discrete coproduct indexed by the bidegrees of a given total degree (`isIso_totalMapf`).

Given bifunctors `F : A ⥤ B ⥤ D` and `F' : A' ⥤ B' ⥤ D'` preserving zero morphisms, additive functors `Φ₁, Φ₂, Φ`, and isomorphisms `ε a b : Φ(F(a, b)) ≅ F'(Φ₁ a, Φ₂ b)` natural in each variable, `mapBifunctorBicomplexIso` gives the bicomplex isomorphism `Φ(F(K, L)) ≅ F'(Φ₁ K, Φ₂ L)`. When the total complexes exist and `Φ` preserves the same degreewise coproducts, `mapBifunctorTotalIso` identifies `Φ(Tot F(K, L))` with `Tot F'(Φ₁ K, Φ₂ L)`; it is `totalIso` inverted, followed by the total of the bicomplex isomorphism. `ι_mapBifunctorTotalIso_hom` and `ι_mapBifunctorTotalIso_inv` compute it on every bidegree summand as `ε` and its inverse, and `mapBifunctorTotalIso_inv_naturality` checks the naturality of its inverse in two maps of complexes.

The module docstring also lists naturality of `totalMap` in the bicomplex and naturality of the forward comparison of total complexes; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TotalComplexTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 21 are kept. The 3 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.mapBifunctorTotalIso_hom_naturality`, `HomologicalComplex₂.totalIso_hom_eq_totalMap`, `HomologicalComplex₂.totalMap_naturality`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
