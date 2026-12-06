# Pullback of degree-zero functions along the Proj structure morphism

Module `StacksFrontier.AlgebraicGeometry.ProjEulerSequence.StructureMorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a nonnegatively graded commutative ring `A`, `ι_basicOpen_one_comp_toSpecZero` expresses the structure morphism `Proj A ⟶ Spec A₀` on `D₊(1)` using the affine standard chart and the map from `A₀` to the degree-zero localization at `1`. `toSpecZero_appTop_val` computes the value at any homogeneous prime `x` of the global pullback of `z ∈ A₀`: in the ordinary localization at the prime complement it is `z / 1`. The proof uses the standard-open formula at `1`, cancels the open-subscheme comparisons, and evaluates the remaining restriction on sections pointwise.

For `R[T₀, …, Tₙ]` with total-degree grading, `ΓSpecIso_inv_comp_projToSpecCoeff_appTop` factors the coefficient pullback through the degree-zero map. `projToSpecCoeff_appTop_val` then gives `C r / 1`, where `C r` is the constant polynomial with coefficient `r ∈ R`. The formulas are for global sections and pointwise values in localizations.

The module docstring also announces that the coordinate derivatives annihilate pulled-back functions and packages them as a relative derivation; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjEulerSequence/StructureMorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 7 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjEulerSequence.pderivApp_app_eq_zero`, `Stacks.AlgebraicGeometry.ProjEulerSequence.pderivSheafDerivation`, `Stacks.AlgebraicGeometry.ProjEulerSequence.projToSpecCoeff_app_algebraMap_val`, `Stacks.AlgebraicGeometry.ProjEulerSequence.sectionEval`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
