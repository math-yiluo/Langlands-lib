# Right tensoring by an invertible module sheaf

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerBridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `𝒪` be a presheaf of commutative rings on a site whose underlying ring presheaf is a sheaf, with weak sheafification of abelian groups and locally bijective weak equivalences. The two instances of the file say that for an invertible sheaf L of `𝒪`-modules, right tensoring `M ↦ M ⊗ L` (the functor `(sheafTensor _).flip.obj L`) is an equivalence. `Stacks.SheafOfModules.isEquivalence_tensorRightFunctor_of_isInvertible` takes invertibility as `AlgebraicGeometry.SheafOfModules.IsInvertible` and is `Stacks.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence`. `isEquivalence_tensorRightFunctor_of_stacksIsInvertible` takes it as `Stacks.SheafOfModules.IsInvertible`, transports it to the first predicate by `IsInvertible.toAlgebraicGeometry`, and applies the first instance.

The module docstring also announces that the two integer tensor powers built from these predicates are equal; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.Invertible.tensorPower_eq_tensorPower`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
