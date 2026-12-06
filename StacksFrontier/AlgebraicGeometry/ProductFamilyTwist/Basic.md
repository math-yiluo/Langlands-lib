# Multiplying generating families of sections of line bundles

Module `StacksFrontier.AlgebraicGeometry.ProductFamilyTwist.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`prodSection` and `prodFamily` tensor global sections and families of global sections. The nonvanishing open of a product is the intersection of the factor opens for invertible modules. Consequently the product family generates each stalk when both input families do. `prodPowFamily` transports this to sections of Lᶜ from sections of Lᵃ and Lᵇ when a+b=c, and reindexes the pair of finite families by the product projective coordinates.

`FamilyImmersionTwist` records a finite stalk-generating family in one degree for which every morphism over the base with the prescribed chart ratios is an immersion. `ProductFamilyImmersion` is the assertion that the immersion property for the first family persists for the product with a second generating family. Assuming it, `familyImmersionTwist_add` adds the two degrees. `exists_familyImmersionTwist_of_chartImmersion` obtains a starting family, in a degree N ≥ 1, from `ChartImmersion`, and `hasImmersionTwistOver_of_familyImmersionTwist` uses `TwistPullback` to give the identification with the pullback of 𝒪(1).

`exists_immersion_projectiveSpaceOver_of_isAmple` proves the eventual-degree conclusion for an ample invertible L and a locally finite type map f, with four additional inputs: identification of the twist for a morphism built from a family, the initial chart immersion, preservation under products, and eventual generation of the powers. Through `immersionTwistGap_of_productFamilyImmersion`, it starts at degree N and, for each d at least N + d₁ (d₁ the bound of eventual generation), multiplies by a generating family in degree d − N. This is a reduction of Tag 01VS, not an assertion that any of those four inputs follows from ampleness in this file. The module docstring also announces the twist of the product-family morphism, the conclusion in the degrees N + d k and a closing `example` comparing the hypotheses with the tag's binders, none of which is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProductFamilyTwist/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 19 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.ProductFamilyTwist.exists_hom_twist_prodPowFamily`, `Stacks.ProductFamilyTwist.exists_pos_generatesStalks_tensorPowModule`, `Stacks.ProductFamilyTwist.hasImmersionTwistOver_multiples_of_isAmple`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
