# Degree-zero base change and standard affine charts of Proj

Module `StacksFrontier.AlgebraicGeometry.Blowup.ProjChartSquare`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `𝒜 : ℕ → Submodule R A` grade the commutative `R`-algebra `A` and let `S` be a commutative `R`-algebra, all in one universe. `zeroBaseChange` is the ring map `S ⊗[R] 𝒜 0 →+* (S ⊗[R] 𝒜) 0` to the degree-zero part of the base-changed grading, built from the `S`-algebra structure and the degree-zero part of `includeRight`. It agrees with `Submodule.toBaseChange` (`zeroBaseChange_eq_toBaseChange`), which is bijective because the grading decomposes `A` into `R`-module summands; `zeroBaseChangeEquiv` is the resulting ring isomorphism. Hence the square of degree-zero rings over `R → S` is a pushout (`isPushout_gradedZeroRingHom`) and the square of their spectra is cartesian (`isPullback_Spec_gradedZeroRingHom`).

For `a ∈ 𝒜 d`, `isPullback_Spec_awayMap_toZero` shows that the standard chart `Spec (Away (S ⊗[R] 𝒜) (1 ⊗ₜ a))` is the fibre product of the chart `Spec (Away 𝒜 a)` with `Spec` of the degree-zero part of the base change over `Spec (𝒜 0)`. Both charts are base changes along `R → S` (`Blowup.AwayBaseChange`), so the chart square is obtained by cancelling the cartesian degree-zero square below it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ProjChartSquare.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
