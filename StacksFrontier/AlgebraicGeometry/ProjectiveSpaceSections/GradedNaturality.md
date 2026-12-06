# Graded naturality of morphisms to Proj from global sections

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceSections.GradedNaturality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A, B` be nonnegatively graded commutative rings, `ϕ : A → B` a graded homomorphism, and `f : B → Γ(X, 𝒪_X)` a ring homomorphism. Assume `B₊ ⊆ ϕ(A₊)B` and that the images of `B₊` under f and of `A₊` under `f ∘ ϕ` generate the unit ideal in `Γ(X, 𝒪_X)`. In `AlgebraicGeometry.Proj`, `fromOfGlobalSections_comp_map` gives
`Proj (ϕ) ∘ g_f = g_(f ∘ ϕ), g_f : X → Proj B,`
where `g_f` is `fromOfGlobalSections`. `fromOfGlobalSections_congr` gives equality for equal defining homomorphisms, independently of the proofs of the unit-ideal condition.

For `t ∈ A_d`, `awayMap_comp_localizationMap` compares the maps from `(A_t)₀` to `Γ(X, 𝒪_X)_(f(ϕ(t)))` by sending `a/t^m` on both routes to `f(ϕ(a))/f(ϕ(t))^m`. For `d > 0`, `stacks_toBasicOpenOfGlobalSections_comp_basicOpenIsoSpec_hom` uses this identity on the affine models of `D₊(ϕ(t))` and `D₊(t)`, and `toBasicOpenOfGlobalSections_ι_comp_map` gives the resulting equality of chart morphisms into `Proj A`. The global equality is checked on the opens `D_X(f(ϕ(t)))` for positive-degree homogeneous `t ∈ A`, using the unit-ideal condition for `f ∘ ϕ`, not just the cover for f.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceSections/GradedNaturality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Proj.toBasicOpenOfGlobalSections_comp_basicOpenIsoSpec_hom` is `AlgebraicGeometry.Proj.stacks_toBasicOpenOfGlobalSections_comp_basicOpenIsoSpec_hom` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
