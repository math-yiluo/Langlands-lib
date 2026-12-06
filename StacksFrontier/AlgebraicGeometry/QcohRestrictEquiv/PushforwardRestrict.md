# Localizing the pullback–pushforward adjunction over opens

Module `StacksFrontier.AlgebraicGeometry.QcohRestrictEquiv.PushforwardRestrict`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` be a morphism of schemes, `V` an open of `S` and `U = f ⁻¹ᵁ V`. `pushRestrict` compares direct image followed by restriction to `V` with restriction to `U` followed by direct image along `f|_U` (with the corresponding changes of coefficient sheaf); it is the Beck–Chevalley comparison `Stacks.CategoryTheory.beckChevalley` of the square of right adjoints `rightSquare`, and `pushRestrict_app` writes it as the three-fold composite of `beckChevalley_app`. Over an open `W` of `V` its component is the transport of sections of `M` along `f ⁻¹ᵁ (V.ι ''ᵁ W) = U.ι ''ᵁ ((f|_U) ⁻¹ᵁ W)` (`pushRestrict_app_val_app`): each factor acts by one restriction map, and three restriction maps between the same opens agree with one (`Stacks.CategoryTheory.map_map_map_apply`, for a functor out of a thin category). Hence each component is invertible (`isIso_pushRestrict_app_val_app`, `isIso_pushRestrict_app`).

`isIso_restrict_unit_iff` and `isIso_restrict_counit_iff` feed this into `Stacks.CategoryTheory.isIso_map_unit_iff` and `isIso_map_counit_iff`: the unit (counit) of `AffineQcohEquivalence.pullbackPushforwardAdjunction` at `f`, restricted to `V` (to `U`), is invertible if and only if the unit (counit) at `f|_U` is invertible at the restricted module. With the locality of invertibility (`isIso_of_isIso_pushRestrictRing`, and `isOpenCover_preimage` for the cover of `X`), the unit and the counit are invertible as soon as they are over each member of an open cover of `S` (`isIso_unit_of_isIso_unit_resPreimage`, `isIso_counit_of_isIso_counit_resPreimage`), in particular over the affine opens of `S` (`isIso_unit_of_isIso_unit_affineOpens`, `isIso_counit_of_isIso_counit_affineOpens`).

## Watch for

The statements hold for arbitrary modules and use no hypothesis on `f`; they are local-to-global criteria for the adjunction of Stacks Tag 01SB, not a proof that its unit and counit are invertible. The module docstring announces invertibility of the whole square as a separate result, which is not in the file; the file has its componentwise form `isIso_pushRestrict_app`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QcohRestrictEquiv/PushforwardRestrict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 14 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.QcohRestrictEquiv.isIso_pushRestrict`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
