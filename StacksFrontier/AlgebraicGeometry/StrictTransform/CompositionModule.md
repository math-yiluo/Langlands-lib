# Composition for modules on strict-transform schemes

Module `StacksFrontier.AlgebraicGeometry.StrictTransform.CompositionModule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed immersion i : Z → X, `Stacks.ClosedImmersion.pullbackPushforwardCounitIso` is the isomorphism i^* i_* G ≅ G for every module G on Z: the counit of the adjunction is invertible because pushforward along a closed immersion is fully faithful.

For f : X → S and an ideal sheaf I on S, `AlgebraicGeometry.strictTransformBlowUpModule f I F` is the pullback of the strict transform of F along the blowup in I to the strict transform of X, a closed subscheme of the base change. `pushforwardStrictTransformBlowUpModuleIso` identifies its pushforward with the strict transform of F: Tag 080E part (2) (`strictTransformSheafBlowUpIso`) puts the strict transform in the essential image of the pushforward, so the unit of the adjunction is an isomorphism there.

`exists_strictTransformBlowUpModule_iso_comp` is Tag 080I for this module. Let b : Bl_I S → S be the blowup, J an ideal sheaf on Bl_I S, K an ideal sheaf on S with Supp K = Supp I ∪ b(Supp J), and `e` an isomorphism over S from the composite of the two blowups to the blowup in K. For quasi-coherent F there is an isomorphism k from the iterated strict transform of X to the strict transform of X in K, compatible through `e` with the maps to the blowups, and the iterated module is isomorphic to the pullback along k of the module for K. The proof combines the two parts of Tag 080I (`strictTransformSheaf_comp_blowUp` and `strictTransform_comp_blowUp`), Tag 080G for the closed immersion of the strict transform (`sheafPushforwardIso`) and the two isomorphisms above.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/StrictTransform/CompositionModule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
