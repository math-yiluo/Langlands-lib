# Module-valued and group-valued cohomology over an open vanish together

Module `StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.VanishingTransfer`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a topological space X (in one universe u) and U an open, with the standing hypotheses of `Hgroup`: abelian sheafification on the site of opens, the morphisms that sheafification inverts being the locally bijective ones, and enough injectives in `SheafOfModules R`. For a sheaf of R-modules F and n ∈ ℕ, `isZero_rightDerived_evaluation_iff_isZero_hgroup` proves that the n-th right derived functor of the R(U)-module-valued sections functor `SheafOfModules.evaluation R (op U)` is zero at F exactly when the cohomology group `Hgroup R U n F` = Hⁿ(U, F) is zero. The proof applies the isomorphism `rightDerivedEvaluationForgetIso` after forgetting the module structure, which preserves and reflects being a zero object. The module docstring cites Tags 01F1 and 01E3.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/ModuleComparison/VanishingTransfer.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
