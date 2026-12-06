# A chartwise monomorphism criterion for projective maps

Module `StacksFrontier.AlgebraicGeometry.Segre.Mono`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `L` be an invertible module on a scheme `X` and `s₀, …, sₙ` global sections whose nonvanishing charts `X_{sᵢ}` cover `X`, so that they define `φ = morphismAtUniverse L s hs : X ⟶ ℙⁿ_ℤ` (Tag 01NF). If every chart `X_{sᵢ}` is affine and every `chartHom L s i : ℤ[T₀, …, Tₙ] → Γ(X_{sᵢ}, 𝒪)`, sending `Tₖ` to `sₖ / sᵢ`, is surjective, then `φ` is a monomorphism (`Stacks.ProjectiveSpaceSections.mono_morphismAtUniverse`).

For one affine chart with surjective `chartHom`, the chart morphism is a monomorphism (`mono_chartMorphism`): it is `Proj.fromOfGlobalSections` of `chartHom`, which sends `Tᵢ` to `1`, so `AlgebraicGeometry.Proj.mono_fromOfGlobalSections` applies. Being a monomorphism is Zariski-local on the target, the standard opens `D₊(Tᵢ)` cover `ℙⁿ`, and `φ⁻¹D₊(Tᵢ) = X_{sᵢ}`, over which `φ` is the chart morphism; a cancellation (`mono_of_mono_fac`) finishes.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Segre/Mono.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
