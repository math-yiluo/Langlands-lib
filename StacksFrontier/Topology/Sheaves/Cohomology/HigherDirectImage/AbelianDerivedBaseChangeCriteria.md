# Invertibility criteria for the derived base change comparison

Module `StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.AbelianDerivedBaseChangeCriteria`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For additive functors F : A ⥤ B, G : B ⥤ D, G' : A ⥤ C, F' : C ⥤ D between abelian categories and `τ : F ⋙ G ⟶ G' ⋙ F'`, `derived F F' G G' τ e` is the descended comparison `RF ⋙ RG ⟶ RG' ⋙ RF'` on bounded below derived categories. The file gives criteria for a component to be invertible.

## Main results

- `isIso_derived_app_Qh_iff`: for K in K⁺(A) at which the derived-functor units of F and G' are invertible, the component at Q(K) is invertible if and only if Q(τ(K)) followed by the unit of F' at G'(K) is. `isIso_derived_app_Qh_of_acyclic` deduces invertibility when moreover the unit of F' at G'(K) is invertible and τ is invertible at every term Kⁿ.
- `isIso_derived_comp_app_iff` (vertical pasting): take a second square `σ : P ⋙ G' ⟶ H ⋙ P'` above the first, with P : A₀ ⥤ A and P' : C₀ ⥤ C preserving injective objects and invertible units for G' and H, and the comparison ρ of the outer rectangle with ρ(M) = τ(P M) ≫ F'(σ(M)). For a complex K of injectives of A₀ at which the comparison of σ is invertible, that of ρ is invertible at K if and only if that of τ is at P(K). `isIso_derived_comp_app_iff'` allows functors equal to P ⋙ F and P' ⋙ F'.
- Horizontal pasting, for squares τ₁, τ₂ composable along the base, G and H exact: `isIso_derived_app_iff_paste` replaces a rectangle ρ : F ⋙ K ⟶ K' ⋙ F'', with K exact, K ≅ G ⋙ H, K' ≅ G' ⋙ H' and ρ matching, by the paste `pasteTrans`. If G' and H' are also exact, `isIso_derived_paste_app_iff_left` (the comparison of τ₂ invertible everywhere) reduces invertibility of the paste at X to that of RH applied to the comparison of τ₁ at X, and `isIso_derived_paste_app_iff_right` (the comparison of τ₁ invertible at X) to that of the comparison of τ₂ at RG'(X).
- `isIso_app_obj₁_of_triangle`: a natural transformation τ : Φ ⟶ Ψ of triangulated functors that commutes with the shift is invertible at the first vertex of a distinguished triangle if it is at the other two (via the morphism of triangles `triangleHom`).

The proofs write each component, through `derived_fac_app`, `derived_paste` and `derived_transport` of the imported files, as a composite with invertible outer factors; the general lemmas `isIso_iff_of_isIso_comp_eq`, `isIso_comp₄_iff`, `isIso_iff_of_comp_eq_comp` and `vertical_chase` handle these shapes. In the vertical case `mapPlus_comp_app` and `comp_rightDerivedFunctorPlusComp_app` give the degreewise identity and its derived form.

## Watch for

Despite its name, `isIso_derived_app_Qh_of_acyclic` assumes invertibility of the unit of F' at G'(K), not acyclicity of the terms. The horizontal criteria take `exactUnitIso` as the isomorphism e.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/AbelianDerivedBaseChangeCriteria.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 15 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.BaseChange.isIso_app_biprod`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
