# Restriction of direct-image ring sheaves to an open

Module `StacksFrontier.AlgebraicGeometry.RelativeSpecFinish.Restriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On an open subscheme, `restrictRing` restricts a sheaf of rings by taking sections on images of opens. For an arbitrary sheaf of rings A on S, the analogous functor on sheaves of modules, `restrictOver`, is left adjoint to pushforward along the restriction map A ⟶ (pushforward of A|_V) (`restrictOverAdjunction`).

For a scheme morphism f and an open V in its target, taking inverse images commutes with viewing an open of V as an open of the target, provided one restricts f to the inverse image of V; `restrictOpensFunctor_comp_eq` states this as an equality of functors. Thus `restrictPushforwardRing_eq` identifies restricting the direct image of the source structure sheaf to V with the direct image for the restricted morphism, as an equality (not only an isomorphism) of sheaves of rings on V.

Since opens form a thin category, the equality of functors is checked on objects (`preimage_image_eq_image_resLE_preimage`, where `resPreimage f V` is the restricted morphism); the equality of sheaves then follows by `congrArg` and `Stacks.CategoryTheory.fullSubcategory_eq_of_obj_eq`, which identifies two sheaves with equal underlying presheaves. `restrictOverAdjunction` is `SheafOfModules.pushforwardPushforwardAdj` applied to the adjunction of the open embedding of V.

The module docstring also announces that the direct image over the restricted morphism has a left adjoint; that result is not in the file. Nothing here proves the equivalence of Tag 01SB.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeSpecFinish/Restriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 10 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.AffineQcohRestriction.isRightAdjoint_pushforwardModules_resLE`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
