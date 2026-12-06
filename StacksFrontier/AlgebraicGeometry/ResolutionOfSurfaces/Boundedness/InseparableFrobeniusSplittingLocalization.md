# Extension of a Frobenius-semilinear additive map to fractions

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.InseparableFrobeniusSplittingLocalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a domain with fraction field `K`, `p ≥ 1` a natural number, and `θ : A → A` additive with `θ(aᵖ z) = a θ(z)`. `Stacks.ResolutionOfSurfaces.exists_frobeniusSplitting_fractionRing` gives an additive `θ_K : K → K` with the same identity for `a, x ∈ K`, and `θ_K(z / s) = θ(z sᵖ⁻¹) / s` for `z, s ∈ A`, `s ≠ 0`.

The value is computed on a chosen representative of each fraction; cross-multiplication and the identity for `θ` make it independent of the representative. Common denominators give additivity, and the identity over `K` follows by writing the scalar as a fraction. The theorem does not assume prime characteristic or `θ(1) = 1`. That `θ_K` maps each localization `S⁻¹A ⊆ K` into itself, which the module docstring draws from the formula, is not stated as a separate result.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/InseparableFrobeniusSplittingLocalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
