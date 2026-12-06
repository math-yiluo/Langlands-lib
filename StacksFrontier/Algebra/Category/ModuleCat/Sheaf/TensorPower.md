# Integer tensor powers from a tensor equivalence

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPower`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring presheaf whose underlying ring presheaf is a sheaf, assume weak sheafification of abelian groups with locally bijective weak equivalences. Then `tensorLeftIsoTensorRight` compares left and right sheaf tensoring by L, and `isEquivalence_tensorRightFunctor_iff` deduces that either is an equivalence exactly when the other is. Assuming that right tensoring is an equivalence e, `tensorPowerEquivalence` takes its integer power and `tensorPower` applies it to the tensor unit. Negative exponents use the inverse equivalence.

The isomorphisms `tensorPowerOneIso` and `tensorPowerSuccIso` identify degree one with L and `L^(⊗n) ⊗ L` with `L^(⊗(n + 1))`; `tensorPower_zero` identifies degree zero with the unit. The successor comparison is the value at the unit of `Stacks.Equivalence.powSuccIso`, the comparison `e (eⁿ M) ≅ eⁿ⁺¹ M` for any autoequivalence `e` of a category: an identity after unfolding the recursion of `powNat` for nonnegative `n`, the counit of the equivalence for negative `n`; `powSuccIso_naturality` proves it natural in `M`, by the same recursion. `tensorPowerSuccIso_natural` is this naturality for tensoring by L, and `tensorPowerReindex` transports along equality of degrees.

The module docstring also lists named right and left tensoring functors as definitions; the file declares no such functors.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CU](https://stacks.math.columbia.edu/tag/01CU) | `tensorPower` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPower.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
