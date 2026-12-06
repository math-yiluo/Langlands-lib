# Orthogonality to shifts under an adjunction

Module `StacksFrontier.AlgebraicGeometry.Duality.KoszulOrthogonality.Abstract`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an adjunction L ⊣ R between preadditive categories with integer shifts, with L commuting with the shifts, `CategoryTheory.ObjectProperty.isZero_map_shift_of_isZero_map` propagates L K = 0 to L(K⟦a⟧) = 0. `CategoryTheory.ObjectProperty.rightOrthogonal_shiftClosure_singleton_rightAdjoint_obj` then puts R Y in the right orthogonal to the shift closure of K: each morphism K⟦a⟧ ⟶ R Y corresponds to a morphism out of the zero object L(K⟦a⟧).

`CategoryTheory.ObjectProperty.isIso_map_unit_of_isIso_counit` separately shows, for any adjunction, that if the counit at L E is invertible, then L(η_E) : L E ⟶ L R L E is invertible, since its composite with that counit is the identity. The last conclusion concerns the image of the unit under L, not the unit itself. The module docstring also announces the equivalence of Tag 09IR under a detection hypothesis and a generation statement, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/KoszulOrthogonality/Abstract.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 3 are kept. The 5 left out are not needed by the results for which the extract is made: `CategoryTheory.ObjectProperty.isIso_unit_iff_rightOrthogonal_shiftClosure_singleton`, `CategoryTheory.ObjectProperty.isIso_unit_of_rightOrthogonal_shiftClosure_singleton`, `CategoryTheory.ObjectProperty.isWeakTriangulatedGenerator_singleton_biprod_of_detection`, `CategoryTheory.ObjectProperty.isZero_of_rightOrthogonal_shiftClosure_singleton_of_isZero_map`, `CategoryTheory.ObjectProperty.rightOrthogonal_shiftClosure_singleton_of_isIso_unit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
