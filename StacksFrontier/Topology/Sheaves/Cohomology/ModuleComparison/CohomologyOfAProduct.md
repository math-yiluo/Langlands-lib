# Vanishing of sheaf cohomology in two indexings

Module `StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.CohomologyOfAProduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a sheaf of rings on a topological space X (in one universe u), U an open, P a sheaf of O-modules, n ∈ ℕ and m ∈ ℤ with m = n. `isZero_hgroup_iff_isZero_rightDerivedPlus_evaluation` proves that the cohomology group Hⁿ(U, P) of `Hgroup`, the n-th right derived functor of abelian-group sections over U, is zero exactly when Rᵐ of the module-valued sections functor `SheafOfModules.evaluation O (op U)` is zero at P, where Rᵐ is the ℤ-indexed `Functor.rightDerivedPlus` on D⁺. The proof identifies Hⁿ(U, P) with the underlying group of the ℕ-indexed derived functor of module-valued sections (`rightDerivedEvaluationForgetIso`) and passes between the two indexings with `DerivedIndexing.isZero_rightDerivedPlus_obj_iff`.

The derived categories are Mathlib's `HasDerivedCategory.standard` construction. The module docstring announces comparison maps for the cohomology of a product in degrees 0 and 1 and the vanishing of H¹ of a product (Tag 0D0A); none of them is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/ModuleComparison/CohomologyOfAProduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 1 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.ModuleComparison.exact_shortComplex_pi`, `Stacks.Cohomology.ModuleComparison.hasLimit_discrete_sheafOfModules`, `Stacks.Cohomology.ModuleComparison.hasLimitsOfShape_discrete_sheafOfModules`, `Stacks.Cohomology.ModuleComparison.isIso_piComparison_rightDerivedPlus_evaluation_zero`, `Stacks.Cohomology.ModuleComparison.isIso_piComparison_rightDerivedPlus_zero`, `Stacks.Cohomology.ModuleComparison.isZero_hgroup_pi_one`, `Stacks.Cohomology.ModuleComparison.isZero_pi`, `Stacks.Cohomology.ModuleComparison.isZero_pi_aux`, `Stacks.Cohomology.ModuleComparison.mono_piComparison_rightDerivedPlus_evaluation_one`, `Stacks.Cohomology.ModuleComparison.mono_piComparison_rightDerivedPlus_one`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
