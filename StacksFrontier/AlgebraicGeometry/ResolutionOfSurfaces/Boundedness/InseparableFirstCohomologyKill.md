# Annihilation on first cohomology from a Frobenius reconstruction identity

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.InseparableFirstCohomologyKill`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a two-dimensional Noetherian normal local domain of prime characteristic p, and B a domain that is a faithful A-algebra. Suppose ρ : B → A lifts the p-th power map, θ : A → A is additive with θ(aᵖ z) = a θ(z), and c • s = ∑ᵢ θ(ρ(bᵢ) ρ(s)) • βᵢ for all s ∈ B, with c ∈ A and bᵢ, βᵢ ∈ B.

Let X → Spec A and Y → Spec B be modifications with X and Y normal, and π : Y ⟶ X finite and surjective, compatible with Spec B → Spec A. `smul_firstCohomology_eq_zero_of_frobenius`: if H¹(X, 𝒪_X) = 0, the image of c in B annihilates H¹(Y, 𝒪_Y).

Proof: θ and the identity extend to the function fields. On the open of X over the punctured spectrum, θ preserves the local rings and functions extend to X, so `rightDerived_map_toSheaf_smulEnd_eq_zero` kills multiplication by c on H¹(X, π_* 𝒪_Y), which is H¹(Y, 𝒪_Y) as π is finite. No nonzero condition on c is needed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/InseparableFirstCohomologyKill.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
