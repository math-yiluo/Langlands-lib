# Base change along the inclusion of an open of the base

Module `StacksFrontier.AlgebraicGeometry.AffineBaseChange.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X ⟶ S and an open V of S, write i = `(f ⁻¹ᵁ V).ι`, j = `V.ι` and `f ∣_ V` : f ⁻¹ᵁ V ⟶ V for the two inclusions and the restriction of f. `restrictSquare` gives i ≫ f = (f ∣_ V) ≫ j. For any sheaf of modules M on X, `isIso_baseChangeNatTrans_restrictSquare` proves that the component at M of the canonical base-change morphism j^* f_* M ⟶ (f ∣_ V)_* i^* M is an isomorphism.

`restrictMate` is the mate of the same square formed with the restriction adjunctions instead of the pullback–pushforward adjunctions. Since inverse image and restriction are both left adjoint to the direct image along an open immersion, `baseChangeNatTrans_restrictSquare` and `baseChangeNatTrans_restrictSquare_app` identify the base-change morphism with `restrictMate` whiskered by isomorphisms. By `restrictMate_app` the latter factors as the image of the restriction unit for i, the direct-image square comparison, and the restriction counit for j. The square comparison and the counit are invertible; `isIso_unit_restrictPushforward` shows that the unit becomes invertible after applying f_* and restricting to V, by the triangle identity and `restrictPushforwardIso`, which gives `isIso_restrictMate_app`. No quasi-coherence or affineness hypothesis is imposed on M or f; the base change is along the open immersion j only.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineBaseChange/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
