# Invertibility of integer tensor powers

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerCoherence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a site with a commutative ring sheaf and the stated weak sheafification and local-bijectivity hypotheses, invertibility is `Stacks.SheafOfModules.IsInvertible`. `isInvertible_of_iso` transports it across a module isomorphism using the equivalence criterion for tensor functors. `isInvertible_tensorSheaf` proves closure under tensor product (Tag 01CT (1), via `tensorProduct_isInvertible`), and `isInvertible_of_tensor_isInvertible` cancels an invertible right factor by cancelling its tensor equivalence; `isInvertible_of_tensorSheaf_isInvertible` restates this cancellation with explicit arguments. `tensorSheafBraiding` is obtained by sheafifying the presheaf interchange, and `tensorSheafBraiding_trans_self` gives its symmetry by functoriality.

For invertible L, the instance `isEquivalence_tensorRightFunctor` supplies the equivalence used to form integer powers. `isInvertible_tensorPower`, also registered as an instance, proves invertibility in every integer degree by induction in both directions from the unit. The increasing step uses the tensor product with L; the decreasing step uses the same successor isomorphism in reverse and cancels L.

The module docstring also announces a braiding scalar on `L^(⊗n) ⊗ L^(⊗n)` and results on the commutativity constraint of Tag 01CU; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CU](https://stacks.math.columbia.edu/tag/01CU) | `isInvertible_tensorPower` | tensor powers are invertible |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerCoherence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 9 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.TensorPower.braidingScalar`, `Stacks.SheafOfModules.TensorPower.braidingScalar_comp_self`, `Stacks.SheafOfModules.TensorPower.braidingScalar_zero`, `Stacks.SheafOfModules.TensorPower.endUnitEquiv`, `Stacks.SheafOfModules.TensorPower.endUnitEquiv_braidingScalar`, `Stacks.SheafOfModules.TensorPower.endUnitEquiv_comp`, `Stacks.SheafOfModules.TensorPower.endUnitEquiv_id`, `Stacks.SheafOfModules.TensorPower.tensorPowerSquareEquivalence`, `Stacks.SheafOfModules.TensorPower.tensorSheafBraiding_self_eq_refl_iff`, `Stacks.SheafOfModules.TensorPower.tensorSheafBraiding_self_eq_refl_of_commutativity`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
