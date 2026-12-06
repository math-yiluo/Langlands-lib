# The degree-one Leray comparison for normal surface modifications

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.LerayFirstCohomologyDimTwo`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`lerayFirstCohomologyExact_of_ringKrullDim_eq_two` proves `LerayFirstCohomologyExact A` for a two-dimensional Noetherian normal local domain `A`: for every modification `f : X ⟶ Spec A` with `X` normal and every `g : X′ ⟶ X` with `X′` normal and `g ≫ f` a modification, there is an injective `A`-linear map `H¹(X, 𝒪_X) → H¹(X′, 𝒪_X′)`, and if it is surjective then `R¹g_*𝒪_X′` has trivial sections. These are two consequences of the low-degree Leray sequence of [Stacks, Tag 0AXF] (1), not the sequence itself.

The general step is `exists_injective_firstCohomology_and_sections_rightDerived_eq_zero`: for any `g : X′ ⟶ X` with `g^♯` an isomorphism and `H²(X, 𝒪_X) = 0`, there is an injective map `H¹(X, 𝒪_X) → H¹(X′, 𝒪_X′)`, semilinear along the map of global section rings, and if it is onto then `Γ(X, R¹g_*𝒪_X′)` is trivial. Its proof pushes forward one injective resolution step `0 → 𝒪_X′ → I → Q → 0` and uses the short-exact-sequence lemmas `isZero_firstCohomology_of_shortExact` and `subsingleton_sections_of_shortExact`; `subsingleton_sections_of_subsingleton` passes from global sections to sections. For the main theorem, `g` is a modification between normal integral schemes, so `g^♯` is an isomorphism, and `H²(X, 𝒪_X)` vanishes because `f` is a modification of a two-dimensional base.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/LerayFirstCohomologyDimTwo.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
