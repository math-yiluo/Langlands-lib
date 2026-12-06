# Gluing objects and checking compactness across two localizations

Module `StacksFrontier.CategoryTheory.Triangulated.CompactGluing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In pretriangulated categories, `exists_glue` uses the adjunctions a_U ⊣ R_U, a_V ⊣ R_V, b_V ⊣ S_V with invertible counits, with a_U, a_V additive and a_U, a_V, b_V, R_V exact, and objectwise base-change isomorphisms a_V R_U A ≅ S_V b_U A, a_U R_V Q ≅ S_U b_V Q, with S_U preserving zero maps (no adjunction is asked of b_U and S_U). Given b_U A ≅ b_V Q, it produces R with a_U R ≅ A and a_V R ≅ Q. Take the fibre of the map from R_U A ⊞ R_V Q to R_V S_V b_V Q; after restriction one summand maps invertibly, leaving the other as the fibre. The conclusion is existence with the stated restrictions, not an equivalence of descent categories.

`isCompactObject_of_isCompactObject_restrict` tests compactness from the two images a_U K, a_V K. Here T has coproducts indexed by `Type w`, the four functors are additive, both counits are invertible, both right adjoints preserve the coproducts tested, a_V is exact and R_U commutes with shifts. The unit of a_U ⊣ R_U must be invertible on objects killed by a_V. The triangle of the unit for a_V ⊣ R_V separates a part in the image of R_V and an a_V-acyclic part; adjunction gives the required Hom comparison on these terms and their shifts, and exactness on triangles gives it for the original family.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/CompactGluing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
