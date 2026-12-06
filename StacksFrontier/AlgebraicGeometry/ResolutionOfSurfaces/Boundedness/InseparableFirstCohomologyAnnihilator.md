# A Frobenius factorization annihilating first cohomology

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.InseparableFirstCohomologyAnnihilator`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an integral scheme `X`, let `θ : K(X) → K(X)` be additive and carry the image of the local ring `𝒪_{X,x}` into itself for every `x` in an open `U`. `thetaApp` acts on sections over subopens of `U` by this function-field operation; its existence is `exists_theta_section`, and uniqueness of sections with a given germ at the generic point gives additivity and compatibility with restriction (`germ_thetaApp`, `thetaApp_add`, `thetaApp_zero`, `thetaApp_res`, packaged as `thetaAddHom`). `thetaHom` gives the resulting map on the restriction–extension `j_* j⁻¹` of the underlying abelian sheaf of `𝒪_X` (`thetaHom_app`). `sheaf_sum_hom_app` computes the components of a finite sum of morphisms of abelian sheaves.

For `π : Y → X` finite surjective between integral schemes, `X` normal, `K(X)` of characteristic `p` and `K(Y)ᵖ` in the image of `K(X)`, `smulEnd_comp_toRestrictExtend_eq_sum` turns an identity `d σ = ∑ᵢ θ((bᵢ σ)ᵖ) eᵢ` on `K(Y)` (with `bᵢ, eᵢ ∈ Γ(Y)`, `d ∈ Γ(X)`) into a sum of sheaf maps factoring through Frobenius and `𝒪_X`. `rightDerived_map_toSheaf_smulEnd_eq_zero` adds `U` nonempty, `Y` normal, `H¹(X, 𝒪_X) = 0` for the underlying abelian sheaf and restriction `Γ(X) → Γ(U)` surjective, and concludes that multiplication by `d` is zero on `H¹(X, π_* 𝒪_Y)` in abelian sheaf cohomology: each summand factors through `H¹(X, 𝒪_X)`, and `H¹(X, π_* 𝒪_Y) → H¹(X, j_* j⁻¹ π_* 𝒪_Y)` is injective.

`firstCohomologyForgetIso` compares module-valued first cohomology with the abelian one after forgetting scalars (Tag 03FD); `rightDerived_map_eq_zero_of_toSheaf` and `isZero_rightDerived_unitAb` transport zero morphisms and vanishing along it.

The module docstring lists a module-valued vanishing theorem for multiplication by `d` that is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/InseparableFirstCohomologyAnnihilator.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
