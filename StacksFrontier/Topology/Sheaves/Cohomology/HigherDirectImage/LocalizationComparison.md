# Localization of higher direct images: the comparison before deriving

Module `StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.LocalizationComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a morphism of ringed spaces in `RingedSpace.{u, u}`, V an open of Y and U = f⁻¹V (`preimageOpen f V`). The file builds the restriction f|_U : U ⟶ V, compares f_* with (f|_U)_* before deriving, and shows that restriction of modules to an open is exact.

## Main definitions and results

- `restrictToOpen X U` is the open subspace (U, 𝒪_X|_U), written out as a reducible definition, and `openSubspaceInclusion` its open immersion into X; `asRingSheafedSpace` forgets commutativity of the structure sheaf.
- `restrictedMorphismBase`, `restrictedMorphismSheafHom` and `restrictedMorphism` give f|_U explicitly by its continuous map x ↦ f(x) and by the maps f^♯ : 𝒪_Y(W) ⟶ 𝒪_X(f⁻¹W) for opens W ⊆ V. `restrictedMorphism_comp_openSubspaceInclusion` proves j_U ≫ f = f|_U ≫ j_V. `isOpenEmbeddingFunctor_obj_le` says that an open W of V, read in Y, lies in V, and `isOpenEmbeddingFunctor_obj_map_restrictedMorphismBase` identifies f⁻¹W computed in U and in X.
- `moduleRestriction X U` is restriction of 𝒪_X-modules to U, with no change of rings. It is a right adjoint (of extension by zero; instance `moduleRestriction_isRightAdjoint`), additive, and a left adjoint (`moduleRestriction_isLeftAdjoint`, of pushforward along the inclusion); hence `moduleRestriction_preservesHomology`, made an instance: restriction is exact.
- `modulePushforwardRestrictIso` is the natural isomorphism (f|_U)_*(ℱ|_U) ≅ (f_*ℱ)|_V. Both sides are pushforwards along composite functors of opens identified by `restrictOpensIso`, and the structure-sheaf maps agree by `structureSheafHom_restrictedMorphism_compatible`; the isomorphism is assembled from `SheafOfModules.pushforwardComp` and `SheafOfModules.pushforwardCongr₂`.
- `rightDerivedPushforwardRestrictIso p`: (Rᵖf_*ℱ)|_V is naturally isomorphic to Rᵖ of the composite ℱ ↦ (f|_U)_*(ℱ|_U), because restriction to V is exact.
- For an additive functor F between abelian categories that preserves homology, `quasiIso_mapHomotopyCategoryPlus_map` shows that F sends quasi-isomorphisms of K⁺ to quasi-isomorphisms, and `isIso_rightDerivedFunctorPlusUnit` (with enough injectives in the source) that the unit of RF on bounded below derived categories is an isomorphism.

The remaining instances say that f_* and (f|_U)_* are right adjoints and that (f|_U)_* is additive.

## Watch for

As the module docstring itself says, the isomorphism Rᵖ(f|_U)_*(ℱ|_U) ≅ (Rᵖf_*ℱ)|_V of Tag 01E5 is not proved: identifying Rᵖ of the composite with Rᵖ(f|_U)_* applied to ℱ|_U needs restriction to preserve injectives (Tag 01E1). The docstring also lists the computation of `modulePushforwardRestrictIso` on sections and the identification of derived restriction with termwise restriction, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/LocalizationComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 34 declarations of the source file 25 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.HigherDirectImage.heq_val_map_eqToHom`, `Stacks.Cohomology.HigherDirectImage.modulePushforwardRestrictIso_hom_app_val_app`, `Stacks.Cohomology.HigherDirectImage.modulePushforwardRestrictIso_hom_app_val_app_heq`, `Stacks.Cohomology.HigherDirectImage.moduleRestrictionDerivedCochainIso`, `Stacks.Cohomology.HigherDirectImage.moduleRestrictionDerivedTermwiseIso`, `Stacks.Cohomology.HigherDirectImage.moduleRestrictionRightDerivedFunctorPlusUnit_isIso`, `Stacks.Cohomology.HigherDirectImage.restrictedMorphismBase_comp_inclusion`, `Stacks.Cohomology.HigherDirectImage.restrictedMorphism_hom_base`, `Stacks.Cohomology.HigherDirectImage.restrictedMorphism_hom_c`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
