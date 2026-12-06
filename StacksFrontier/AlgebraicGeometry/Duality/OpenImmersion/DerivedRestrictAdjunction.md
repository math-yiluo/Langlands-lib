# Derived restriction–pushforward adjunction for open immersions

Module `StacksFrontier.AlgebraicGeometry.Duality.OpenImmersion.DerivedRestrictAdjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open immersion j : X ⟶ Y, `Stacks.Duality.OpenImmersion.derivedRestrict` is the functor j^* : D(𝒪_Y) ⥤ D(𝒪_X) induced by exact restriction of module sheaves. `Stacks.Duality.OpenImmersion.derivedRestrictPushforwardAdjunction` gives j^* ⊣ Rj_* at any models `HasDerivedCategory.{w}` of the two derived categories, by deriving the ordinary adjunction with K-injective resolutions on the pushforward side; the instance `Stacks.Duality.OpenImmersion.isRightAdjoint_derivedPushforward` records that Rj_* is a right adjoint.

Given full subcategories of the two derived categories that are carried into one another by the respective functors, `Stacks.Duality.OpenImmersion.liftDerivedRestrict` and `Stacks.Duality.OpenImmersion.liftDerivedPushforward` give the lifted functors. `Stacks.Duality.OpenImmersion.liftDerivedRestrictPushforwardAdjunction` restricts the adjunction using full faithfulness of the inclusions. The required preservation of the chosen object properties is an input to the lifts. The module docstring also lists the generation step of Tags 09IS and 0A9A and the left-adjoint instance for j^*, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/DerivedRestrictAdjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 6 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Duality.OpenImmersion.isLeftAdjoint_derivedRestrict`, `Stacks.Duality.OpenImmersion.isWeakTriangulatedGenerator_biprod_of_openImmersion`, `Stacks.Duality.OpenImmersion.isZero_of_rightOrthogonal_of_openImmersion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
