# Inverse image of the structure sheaf along an open immersion

Module `StacksFrontier.AlgebraicGeometry.RelativeSpecOpenRestriction.InverseImageIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `j : U ⟶ T` be an open immersion of schemes. The main result, the instance `isIso_inverseImageStructureMap_of_isOpenImmersion`, says that the structure map `inverseImageStructureMap j : j⁻¹𝒪_T ⟶ 𝒪_U`, the adjunct of the comorphism of `j` under the pullback–pushforward adjunction for sheaves of commutative rings, is an isomorphism.

- `naiveInverseImageAdjunction j`: the naive inverse image, precomposition with `W ↦ j(W)` on opens, is left adjoint to the direct image of sheaves of commutative rings; its counit is an isomorphism (`isIso_naiveInverseImageAdjunction_counit_app`).
- `naiveInverseImageStructureMap j`: the adjunct of the comorphism `comorphismSheafHom j` for that adjunction. It is an isomorphism (`isIso_naiveInverseImageStructureMap`), and on sections over an open `W` of `U` it is the isomorphism `Γ(T, j(W)) ≅ Γ(U, W)` of `Scheme.Hom.appIso` (`naiveInverseImageStructureMap_app`).
- General lemmas on adjunctions: for two left adjoints of the same functor, the two adjuncts of a morphism differ by the canonical isomorphism of the left adjoints (`CategoryTheory.Adjunction.homEquiv_symm_eq_leftAdjointUniq_comp`), so whether an adjunct is invertible does not depend on the left adjoint (`isIso_homEquiv_symm_of_isIso`); an adjunct is invertible when the image of the morphism and the counit are (`isIso_homEquiv_symm_of_isIso_map`). Also `TopCat.Sheaf.isIso_of_isIso_app`: a morphism of sheaves of commutative rings that is invertible on every open is an isomorphism.

The counit of the naive adjunction is invertible because the unit `W ⟶ j⁻¹(j(W))` of the adjunction on opens is an equality of opens (`Topology.IsOpenEmbedding.isIso_isOpenMap_adjunction_unit_app`); the naive image of the comorphism is invertible because `j(W)` lies in the range of `j`. Uniqueness of left adjoints then transports invertibility from the naive structure map to `inverseImageStructureMap j`, without computing the sections of the sheaf-theoretic inverse image.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeSpecOpenRestriction/InverseImageIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 15 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.sheafPullback_map_comorphismSheafHom_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
