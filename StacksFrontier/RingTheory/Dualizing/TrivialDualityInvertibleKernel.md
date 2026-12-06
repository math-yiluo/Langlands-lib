# Derived coextension of the unit for an invertible kernel

Module `StacksFrontier.RingTheory.Dualizing.TrivialDualityInvertibleKernel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R → A` be a map of commutative rings (`Algebra R A`, one universe `u`, modules in `max v u`), surjective (`hf`) with kernel `I` an invertible `R`-module (`hI`). The definitions are `Dualizing.InvertibleKernel.kernelModule` (`I`, lifted), `Dualizing.InvertibleKernel.conormal` (`A ⊗_R I`) and `Dualizing.InvertibleKernel.conormalInverse` (`N`, the `A`-linear dual of the conormal module).

## Main results

- `Dualizing.InvertibleKernel.kernelDualCokernelEquiv`: the cokernel of `Dualizing.InvertibleKernel.kernelDualRestriction : R → Hom_R(I, R)` is `N`. Base change of linear forms `Hom_R(I, R) → Hom_A(A ⊗_R I, A)` is surjective because `I` is projective and `R → A` surjective (`Dualizing.InvertibleKernel.conormalDualBaseChange_surjective`), and its kernel is the range of `R → Hom_R(I, R)` because `I` is invertible (`Dualizing.InvertibleKernel.ker_conormalDualBaseChange`).
- From the projective resolution `0 → I → R → A → 0` (`Dualizing.InvertibleKernel.kernelShortComplex`, `Dualizing.InvertibleKernel.kernelShortComplex_shortExact`): `Ext⁰_R(A, R) = 0` (`Dualizing.InvertibleKernel.extZero_eq_zero`), `Ext^{n+2}_R(A, R) = 0` (`Dualizing.InvertibleKernel.extSuccSucc_eq_zero`) and `Ext¹_R(A, R) ≃ N` (`Dualizing.InvertibleKernel.extOneEquivConormalInverse`, via `Dualizing.InvertibleKernel.extOneQuotientEquiv`).
- `Dualizing.InvertibleKernel.derivedHomHomologyEquivExt` (Tag 0A71): `H^q(RHom_R(A, R))` is `Ext^q_R(A, R)` for `q : ℕ`; hence `Dualizing.InvertibleKernel.derivedHomHomology_isZero_of_ne_one` and `Dualizing.InvertibleKernel.derivedHomHomologyOneIso` (`H¹ ≅ N`).
- `Dualizing.InvertibleKernel.derivedHomUnitObjectIsoSingle`: `RHom_R(A, R)`, the value of `Dualizing.derivedHom` at `R` in degree zero, is isomorphic to `N` placed in degree one.
- `Dualizing.InvertibleKernel.derivedTensorIsoOfQuasiIso` (Tag 0BYK) and `Dualizing.InvertibleKernel.derivedTensorIsoOfDerivedIso`: derived change-of-rings tensor functors with quasi-isomorphic, or isomorphic in `D(A)`, tensor factors are isomorphic, for any ring map `f : R →+* A`.
- `Dualizing.InvertibleKernel.surjective_and_invertible_ker_quotient`: the hypotheses hold for `R → R/(x)` with `x` a nonzerodivisor.

## Watch for

The module docstring also announces that the conormal module is invertible with inverse `N`, the complex `N[-1]` and the isomorphism of functors `RHom_R(A, −) ≅ − ⊗ᴸ N[-1]` of Tag 0BZH; none of these is in the file, which does not prove that `N` is a tensor inverse of the conormal module.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/TrivialDualityInvertibleKernel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 50 declarations of the source file 41 are kept. The 9 left out are not needed by the results for which the extract is made: `Dualizing.InvertibleKernel.conormalInverseShift`, `Dualizing.InvertibleKernel.conormalInverseShiftIso`, `Dualizing.InvertibleKernel.conormalInverse_tensor_conormal`, `Dualizing.InvertibleKernel.conormal_invertible`, `Dualizing.InvertibleKernel.derivedHomIsoCanonicalDerivedTensorConormalInverseShift`, `Dualizing.InvertibleKernel.derivedHomIsoDerivedTensorConormalInverseShift`, `Dualizing.InvertibleKernel.invertible_span_singleton`, `Dualizing.InvertibleKernel.kernelDualRestriction_injective`, `Dualizing.InvertibleKernel.surjective_and_invertible_ker_int_quotient`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
