# Coordinate ratios and immersions for product families

Module `StacksFrontier.AlgebraicGeometry.ProductFamilyRatio.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Multiplying two families of sections of invertible modules gives a family on their tensor product. This file compares the projective morphism defined by the products with the morphism defined by the first family, one standard chart at a time.

`ratio_prodFamily` shows that on the common nonvanishing open of sα and tβ, the ratio of sα′tβ to sαtβ is the restriction of sα′/sα. The proof uses uniqueness of the ratio and linearity of multiplication by tβ. `ratio_congr` shows that ratios survive transport by an isomorphism of invertible modules. With reindexing, this gives `ratio_prodPowFamily` for sections of the integer tensor powers Lᵃ and Lᵇ, transported to Lᶜ for a + b = c.

`chartProj` maps the standard chart at Tαβ in ℙⁿᵐ⁺ⁿ⁺ᵐ over S to ℙⁿ over S using the functions Tα′β/Tαβ. These span the unit ideal because the α-th one is 1. For morphisms over the same f with the prescribed chart ratios, `resLE_comp_chartProj` identifies the restricted product morphism followed by this projection with the first morphism on the product chart. The proof compares the two pullback components using the chart coordinate formula and naturality under pullback of global sections.

`productFamilyImmersion` proves `Stacks.ProductFamilyTwist.ProductFamilyImmersion`. For two finite stalk-generating families of powers of an invertible L, the morphism prescribed by the products is an immersion if the morphisms prescribed by the first family are immersions. The product charts cover X, and each restriction is an immersion because its composite with the chart projection is one. This proves the immersion step in the ample embedding argument for arbitrary invertible L. The projection is defined on the specified standard chart.

## References

Stacks Project, Tag 01VS, Tag 01NE, Tag 01CY, Tag 01Q3 and Tag 01WD.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProductFamilyRatio/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
