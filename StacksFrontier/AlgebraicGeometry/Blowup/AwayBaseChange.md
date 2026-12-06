# Base change for a standard affine Proj chart

Module `StacksFrontier.AlgebraicGeometry.Blowup.AwayBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an `ℕ`-graded commutative `R`-algebra `A`, with grading `𝒜` by `R`-submodules, and a homogeneous element `a` of degree `d`, `awayBaseChangeEquiv` identifies the scalar extension of the degree-zero localization at `a` to an `R`-algebra `S` with the degree-zero localization of the base-changed graded algebra at `1 ⊗ₜ a`. The ring map `awayBaseChange` is built from the map on fractions and the scalar map from `S`. No flatness hypothesis on `S` is needed.

Every tensor on the source can be expressed with one common denominator `aⁿ`, using `tensorDivPow` and transition maps that multiply the numerators by powers of `a`. For injectivity, a fraction that is zero in the target has numerator killed by some power of `1 ⊗ₜ a`; since the grading decomposes `A` into `R`-module summands, `S ⊗[R] 𝒜 m → S ⊗[R] A` is injective, so the corresponding power of `a` already kills the numerator inside `S ⊗[R] 𝒜 m` and the fraction is zero after enlarging the denominator. For surjectivity, lift a homogeneous numerator through that identification. `awayBaseChange_tmul` describes the map on pure tensors, and `awayBaseChangeEquiv_apply` confirms that the equivalence has the stated forward map.

`isPushout_awayMap` gives the pushout square of the four rings, and `isPullback_Spec_awayMap` takes spectra to get a cartesian square of affine schemes. This is a single-chart comparison, not the whole-Proj cartesian theorem of Tag 01NO.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/AwayBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 28 are kept. The 3 left out are not needed by the results for which the extract is made: `HomogeneousLocalization.algebraMap_mem_graded_zero`, `HomogeneousLocalization.instIsScalarTowerSubtypeMemSubmoduleOfNat_stacksFrontier`, `HomogeneousLocalization.smul_eq_fromZeroRingHom_mul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
