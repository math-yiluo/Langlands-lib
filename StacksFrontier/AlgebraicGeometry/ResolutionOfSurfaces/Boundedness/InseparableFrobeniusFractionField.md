# Extension of Frobenius reconstruction to fraction fields

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.InseparableFrobeniusFractionField`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For domains A → B with fraction fields K and L and compatible maps A → K → L, A → B → L, assume ρ : B → A lifts the p-th power map, and θ_K : K → K is additive, extends the additive θ : A → A, and satisfies θ_K(aᵖ x) = a θ_K(x) for a, x ∈ K. Given c • s = ∑ᵢ θ(ρ(bᵢ) ρ(s)) • βᵢ for every s ∈ B, `smul_eq_sum_frobeniusSplitting_fractionRing` gives

  c σ = ∑ᵢ θ_K(kᵢ) βᵢ

in L for every σ ∈ L, whenever kᵢ ∈ K has image (bᵢ σ)ᵖ in L. The proof writes σ = s / t with s, t ∈ B and t ≠ 0, rewrites it as s tᵖ⁻¹ / ρ(t) with ρ(t) ∈ A, applies the identity to the numerator s tᵖ⁻¹, and uses the semilinearity of θ_K to cancel the denominator. The elements kᵢ and the extension θ_K are inputs.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/InseparableFrobeniusFractionField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
