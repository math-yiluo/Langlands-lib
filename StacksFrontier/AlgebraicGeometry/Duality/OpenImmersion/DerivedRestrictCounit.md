# Invertibility of the derived counit for open immersions

Module `StacksFrontier.AlgebraicGeometry.Duality.OpenImmersion.DerivedRestrictCounit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`CategoryTheory.Adjunction.isIso_derivedε` gives invertibility of the counit of a derived adjunction when the comparison α for the left derived functor and the original counit are invertible: the derived counit is the descent of α followed by the counit, so the identity is a second right derived functor of the same functor. `Stacks.SmallDerivedCategory.isIso_homotopyAdjunction_counit` carries invertibility of an ordinary counit to the corresponding homotopy categories degreewise. `Stacks.SmallDerivedCategory.isIso_derivedAdjunction_counit` combines these steps for `Stacks.SmallDerivedCategory.derivedAdjunction`, with an exact left functor and K-injective resolutions on the right.

For an open immersion j : X ⟶ Y, the ordinary restriction–pushforward counit is invertible. The instances `Stacks.Duality.OpenImmersion.isIso_derivedRestrictPushforwardAdjunction_counit` and `Stacks.Duality.OpenImmersion.isIso_derivedRestrictPushforwardAdjunction_counit_app` give j^*Rj_*E ≅ E for every E in D(𝒪_X), at any models `HasDerivedCategory.{w}` of the two derived categories. This gives full faithfulness of Rj_*; the unit at an arbitrary object of D(𝒪_Y) need not be invertible.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/DerivedRestrictCounit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
