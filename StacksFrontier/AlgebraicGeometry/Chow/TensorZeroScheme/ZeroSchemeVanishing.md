# Kernels of morphisms and vanishing of pulled-back sections

Module `StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.ZeroSchemeVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.Divisors.factorsThrough_closedImmersion_iff`: a morphism f : W ⟶ B factors through a closed immersion j : A ⟶ B exactly when ker j ≤ ker f; the factorization is `IsClosedImmersion.lift`. `le_ker_iff_factorsThrough`: a quasi-coherent ideal sheaf I on X lies in ker f exactly when f factors through the closed subscheme cut out by I, whose inclusion has kernel I. With Stacks 02OR this gives `pullbackGlobalSections_eq_zero_iff_le_ker`: for a global section σ of an invertible module L, f^*σ = 0 exactly when the ideal of the zero scheme of σ lies in ker f.

`hom_app_eq_zero_iff_of_isIso`: an isomorphism of sheaves of modules sends a section to zero only if it is zero. Applied to the isomorphism f^*g^*L ≅ (g ∘ f)^*L, it gives `pullbackGlobalSections_comp_eq_zero_iff`: (g ∘ f)^*σ = 0 exactly when f^*(g^*σ) = 0, and `pullbackGlobalSections_comp_eq_zero`: if g^*σ = 0 then (g ∘ f)^*σ = 0. Neither needs L invertible.

The module docstring also announces the iterated-pullback isomorphism, transport along an isomorphism of modules and an inverse-image criterion; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/TensorZeroScheme/ZeroSchemeVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 6 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Divisors.comap_le_ker_iff`, `Stacks.Divisors.pullbackCompIso`, `Stacks.Divisors.pullbackGlobalSections_iso_eq_zero_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
