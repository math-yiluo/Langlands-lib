# Multiplication of integer tensor powers

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerMultiplication`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an arbitrary autoequivalence e of a category, `Stacks.Equivalence.powSucc_app` identifies the successor comparison `CategoryTheory.Equivalence.powSucc` of the integer powers of e (the library's addition law at right exponent one), evaluated at an object, with `Stacks.Equivalence.powSuccIso`, for every integer; `powSucc_app_ofNat` and `powSucc_app_negSucc` are its two cases.

For modules over a commutative ring sheaf on a site with weak sheafification of abelian groups and locally bijective weak equivalences, `tensorRightFunctorObjIso` identifies right tensoring by `X ⊗ Y` with right tensoring by Y followed by X, and `tensorRightUnitIso` identifies right tensoring by the structure sheaf with the identity. Assume right tensoring by L is an equivalence e. The natural isomorphism `powFunctorIsoTensorRight` identifies the functor of `e^m` with right tensoring by `L^(⊗m)`. For `m ≥ 0` it is built from the unit isomorphism, the identification of `L^(⊗1)` with L, and the successor comparison `tensorRightFunctorPowSuccIso`; for negative m it steps backwards with `cancelRightEquivalence`, which cancels the fully faithful equivalence on the right.

For integers `n, m`, `tensorPowerMulIso` converts `L^(⊗n) ⊗ L^(⊗m)` into application of `e^m` to `L^(⊗n)`, then applies the addition law for powers of e at the unit. This gives the canonical isomorphism with `L^(⊗(n + m))`, including negative exponents. The file also defines the tensor product `tensorSheafMapIso` of two isomorphisms and proves that `tensorPowerReindex` is the transport isomorphism (`tensorPowerReindex_eq_eqToIso`).

The module docstring also announces the unit and degree-one normalizations of `tensorPowerMulIso` and a cast lemma for the addition law; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CU](https://stacks.math.columbia.edu/tag/01CU) | `tensorPowerMulIso` | canonical multiplication |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerMultiplication.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 16 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Equivalence.comp_congr`, `Stacks.Equivalence.powAdd_app_cast`, `Stacks.SheafOfModules.TensorPower.tensorPowerMulIso_one_right`, `Stacks.SheafOfModules.TensorPower.tensorPowerMulIso_zero_right`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
