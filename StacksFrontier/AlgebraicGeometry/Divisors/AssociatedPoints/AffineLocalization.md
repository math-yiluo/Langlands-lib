# Localizing the sections of a quasi-coherent sheaf at a point

Module `StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.AffineLocalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F` be a sheaf of modules on a scheme `X` and `x ∈ U`. `AlgebraicGeometry.affineStalkModule` uses the germ map from `Γ(X,U)` to the local ring to give the stalk `Fₓ` its `Γ(X,U)`-module structure. The germ of a section is linear for this action (`AlgebraicGeometry.affineGerm`); neither definition requires affineness or quasi-coherence.

If `U` is affine and `F` quasi-coherent, `AlgebraicGeometry.affineGerm_isLocalized` exhibits `Fₓ` as the localization of `Γ(U,F)` at the prime `𝔭ₓ` corresponding to `x`. Elements outside the prime act invertibly on the stalk by the local-ring localization theorem (`affineGerm_map_units`). Every element of the stalk becomes the germ of a section after multiplying by such an element (`affine_exists_global_multiple`), and sections with equal germs become equal after multiplication by an element outside the prime (`affineGerm_exists_of_eq`). Equivalently, a section has zero germ if and only if some element outside the prime kills it (`germ_eq_zero_iff_exists_smul_eq_zero_affine`).

On Spec R, `germ_eq_zero_iff_exists_smul_eq_zero` and `spec_exists_global_multiple` prove the two statements for global sections, by representing germs on basic opens, where the sections of a quasi-coherent module are a localization of the global ones. The affine case is reduced to this by restricting F along `IsAffineOpen.fromSpec`: the comparison `fromSpec_appLE_top` identifies the scalar map with the inverse of the spectrum global-sections isomorphism. `fromSpecSectionsLinearEquiv` identifies global sections of the restricted module on `Spec Γ(X,U)` with sections on `U`, and `fromSpecSectionsIso_germ` and `fromSpec_stalk_smul_global` transport the germ and scalar-action formulas.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/AffineLocalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
