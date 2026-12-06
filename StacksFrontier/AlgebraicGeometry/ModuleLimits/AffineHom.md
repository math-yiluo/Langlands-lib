# Detecting maps of quasi-coherent modules by sections on an affine scheme

Module `StacksFrontier.AlgebraicGeometry.ModuleLimits.AffineHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On an affine scheme, a morphism of quasi-coherent sheaves of modules is determined by its map on global sections.

On Spec R, the inverse of Mathlib's equivalence `AlgebraicGeometry.tildeEquiv` acts on morphisms by `moduleSpecΓFunctor`, that is by the map on global sections (`Stacks.AlgebraicGeometry.ModuleLimits.tildeEquiv_inverse_map`). Since the inverse of an equivalence is faithful, two morphisms of quasi-coherent modules on Spec R that agree on global sections are equal (`moduleSpec_hom_ext`).

For an affine scheme X, the canonical morphism Spec Γ(X, ⊤) ⟶ X is an isomorphism (`isIso_fromSpec_top`) whose image is all of X (`image_top_fromSpec`). Restriction of sheaves of modules along an isomorphism of schemes is faithful and full (`restrictFaithful`, `restrictFull`), being isomorphic to pullback. The comparison `affineSectionsIso` between sections of the restriction to Spec Γ(X, U) and sections over an affine open U is natural in the module (`affineSectionsIso_naturality`). Together these give `hom_ext_of_app_top`: two morphisms of quasi-coherent modules on X that agree on global sections are equal. Its proof restricts to Spec Γ(X, ⊤), applies `moduleSpec_hom_ext`, and compares global sections through the bijective map `affineSectionsIso`.

The fullness half, that every Γ(X, ⊤)-linear map of global sections comes from a morphism of modules, which the module docstring announces, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ModuleLimits/AffineHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 9 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ModuleLimits.exists_hom_app_top_eq`, `Stacks.AlgebraicGeometry.ModuleLimits.moduleSpec_exists_hom`, `Stacks.AlgebraicGeometry.ModuleLimits.moduleSpecΓFunctor_map_apply`, `Stacks.AlgebraicGeometry.ModuleLimits.moduleSpecΓFunctor_obj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
