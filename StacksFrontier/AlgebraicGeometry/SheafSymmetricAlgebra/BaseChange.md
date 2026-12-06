# Base change for symmetric powers on affine opens

Module `StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module `N` on a scheme `X` and opens `U ≤ V`, `restrictSemilinear` is the restriction of sections `Γ(N, V) → Γ(N, U)`, semilinear along the restriction map `Γ(X, V) → Γ(X, U)`. The file lifts this to each homogeneous piece of the sectionwise symmetric algebra: `gradedModuleOfLE` makes `Sym^n_{Γ(X, U)}(Γ(N, U))` a `Γ(X, V)`-module by restriction of scalars, and `gradedRestrictₗ` is the induced `Γ(X, V)`-linear map of degree-`n` pieces.

`isBaseChange_gradedRestrictₗ`: for `N` quasi-coherent, `U ≤ U'` affine opens and `n : ℕ`, this map exhibits `Sym^n_{Γ(X, U)}(Γ(N, U))` as the base change of `Sym^n_{Γ(X, U')}(Γ(N, U'))` along `Γ(X, U') → Γ(X, U)`. The proof combines the base-change property of the section restriction with `SymPow.baseChangeEquiv`, checking agreement on products of degree-one elements by `SymPow.symAlgBaseChangeHom_one_tmul_prod_ι`.

In negative degree both pieces vanish, so `isBaseChange_gradedRestrictₗ_of_neg` holds without the affine or quasi-coherent hypotheses. `isBaseChange_gradedRestrictₗ_int` combines both cases for every `n : ℤ`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 11 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SymGraded.restrictSemilinear_eq_restrictₗ`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
