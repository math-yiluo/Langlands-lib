# Comparison of successor isomorphisms for natural iterates

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerBridgeSuccIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The library has two copies of the successor comparison for iterates of an autoequivalence. For an autoequivalence `e : A ≌ A` of a category and all `n : ℕ` and `M : A`, `Stacks.SheafOfModules.Invertible.powNatSuccIso_eq` shows that the copy `Stacks.SheafOfModules.Invertible.powNatSuccIso e n M` equals `Stacks.Equivalence.powNatSuccIso e n M`. The proof is by recursion on n: both sides agree definitionally at `n = 0` and `n = 1`, and the case `n + 2` at M is the case `n + 1` at `e.functor.obj M`.

The module docstring also announces the agreement of the two copies for inverse and integer iterates and of the resulting tensor-power isomorphisms; none of these is in the file, which treats only nonnegative iterates.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerBridgeSuccIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.Invertible.powNatInverseSuccIso_eq`, `Stacks.SheafOfModules.Invertible.powSuccIso_eq`, `Stacks.SheafOfModules.Invertible.tensorPowerOneIso_eq`, `Stacks.SheafOfModules.Invertible.tensorPowerReindex_eq`, `Stacks.SheafOfModules.Invertible.tensorPowerSuccIso_eq`, `Stacks.SheafOfModules.Invertible.tensorPowerSuccIso_hom_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
