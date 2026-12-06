# Dominance, separatedness and properness in Chow gluing

Module `StacksFrontier.AlgebraicGeometry.ChowNoetherian.Dominance`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isSchemeTheoreticallyDominant_toImage`: a quasi-compact morphism maps scheme-theoretically dominantly to its scheme-theoretic image (injectivity on affine sections). `IsSchemeTheoreticallyDominant.of_comp_isOpenImmersion`: if b is an open immersion and a ≫ b is quasi-compact and scheme-theoretically dominant, so is a, since a is a pullback of a ≫ b along b.

`eq_of_comp_isSchemeTheoreticallyDominant`: if q : X ⟶ S is separated, f, g : V ⟶ X agree over S, and a ≫ f = a ≫ g for a scheme-theoretically dominant a, then f = g. Their equalizer over S is a closed immersion through which a factors, hence an isomorphism.

`isIso_pullbackLift_of_isProper_of_isDominant`: if a : V ⟶ Y is a dominant open immersion, b : V ⟶ U is proper, i : U ⟶ X is an open immersion, p : Y ⟶ X is separated and a ≫ p = b ≫ i, the lift V ⟶ Y ×_X U is an isomorphism, being an open immersion that is proper and dominant. `surjective_of_isProper_of_dense_section`: a proper morphism with a section over a dense open is surjective.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ChowNoetherian/Dominance.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
