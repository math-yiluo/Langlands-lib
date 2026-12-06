# Comparison of twists for a graded ring map

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.Twist.Comparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a graded map φ : 𝒜 → ℬ of nonnegatively graded commutative rings with ℬ₊ ⊆ φ(𝒜₊)ℬ, write r = `Proj.map φ` : Proj ℬ → Proj 𝒜. `fibreMap` at a point of Proj ℬ is the induced map of full localizations at its prime and the contracted prime; it applies φ to numerator and denominator (`fibreMap_mk`). `sectionsMap` sends a section of 𝒪(n) on an open U to one on r⁻¹(U), pointwise. The local fractions defining 𝒪(n) have numerator degree equal to denominator degree plus n; φ preserves the integer-indexed grading (`map_mem_integerGrading`), which proves `locallyModuleFraction_sectionFun`.

The pointwise maps are semilinear over the structure-sheaf map of r (`fibreMap_smul`, `fibreMap_val_smul`) and commute with restriction. Thus `pushforwardTwistMap` gives a morphism `𝒪_{Proj 𝒜}(n) ⟶ r_* 𝒪_{Proj ℬ}(n)`, and `twistMap` is its adjoint transpose θ : `r^* 𝒪_{Proj 𝒜}(n) ⟶ 𝒪_{Proj ℬ}(n)` (`homEquiv_twistMap`). The twist index n is any integer. Nothing is asserted about invertibility of the comparison for a general graded map.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/Twist/Comparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
