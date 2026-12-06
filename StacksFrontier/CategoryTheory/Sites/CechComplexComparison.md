# Comparing Čech complexes from their intersection terms

Module `StacksFrontier.CategoryTheory.Sites.CechComplexComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `U₁ : ι → C₁`, `U₂ : ι → C₂` be families indexed by the same type, `P₁`, `P₂` presheaves with values in preadditive categories with products, and `G₁`, `G₂` functors into a common preadditive target. Isomorphisms `e x` between the values `G₁(P₁(inter U₁ x))` and `G₂(P₂(inter U₂ x))` on matching finite intersections, given for nonempty tuples `x` only, assemble to degreewise isomorphisms using the product universal property (`cechComparisonHom`, `cechComparisonInv`, `cechComparisonIsoDeg`). Compatibility with the reindexing maps `interMap` makes them commute with each coface. Additivity of `G₁`, `G₂` then identifies the differentials (`cechComparisonHom_comm_d`), giving an isomorphism of the two Čech complexes pushed into the target, `cechComparisonIso`.

The construction assumes, as explicit hypotheses, that `G₁` and `G₂` preserve the products that form the terms (`isLimitFanMap` gives the image of a term as a product when the functor preserves it). For a finite index type, additivity of the functors supplies this for the finite products: `cechComparisonIsoOfAdditive`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/CechComplexComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
