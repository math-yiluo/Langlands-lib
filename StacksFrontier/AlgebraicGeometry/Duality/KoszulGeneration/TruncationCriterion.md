# Cohomology of upper truncations and adjunction vanishing

Module `StacksFrontier.AlgebraicGeometry.Duality.KoszulGeneration.TruncationCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the derived category D(C) of an abelian category C, at any model `HasDerivedCategory.{w}`, `Stacks.DerivedTruncation.isIso_homologyMap_truncLEι` shows that τ_{≤a}K ⟶ K induces an isomorphism on Hⁱ for i ≤ a. In the truncation triangle τ_{≤a}K ⟶ K ⟶ τ_{≥a+1}K the third vertex has zero cohomology in degrees i − 1 and i, and the homology sequence gives both monicity and epimorphy.

For an adjunction L ⊣ R, `Stacks.DerivedTruncation.subsingleton_hom_rightAdjoint_obj_of_isZero` shows that if `L.obj X` is zero, then `X ⟶ R.obj Y` is a subsingleton for every Y, by transport through the adjunction bijection to morphisms out of `L.obj X`. These are separate categorical facts and do not give an orthogonality criterion for a Koszul complex on their own. The module docstring also lists the vanishing of the homology of τ_{≤a}K above a, a homology criterion for invertibility of τ_{≤a}φ and two one-sided implications for the first map of a distinguished triangle, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/KoszulGeneration/TruncationCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.DerivedTruncation.isIso_truncLE_map_iff_forall_isIso_homologyMap`, `Stacks.DerivedTruncation.isIso_truncLE_map_of_isZero_homology_obj₃`, `Stacks.DerivedTruncation.isZero_homology_obj₃_of_isIso_truncLE_map`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
