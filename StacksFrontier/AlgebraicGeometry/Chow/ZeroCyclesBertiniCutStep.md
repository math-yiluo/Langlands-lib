# The subspace of sections vanishing at a point

Module `StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniCutStep`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module M on a scheme X, a global section s vanishes at y (y lies outside its nonvanishing open) exactly when its germ at y lies in 𝔪_y · M_y (`Stacks.Chow.BertiniChain.notMem_nvOpen_iff`). Over a field k, for `f : X ⟶ Spec k`, an ideal sheaf I, an invertible L and `m ∈ ℤ`, `Stacks.Chow.BertiniChain.vanishingAtSubmodule` is the k-subspace of `vanishingSections` (the sections of L^{⊗m} vanishing on the closed subscheme of I) consisting of those that vanish at y; it is closed under the linear operations by the germ criterion.

If y lies outside `I.support` and these sections generate the stalks of L^{⊗m} off the support (`GeneratesOffSupport`), the subspace is proper (`vanishingAtSubmodule_ne_top`): stalk generation gives a section not vanishing at y.

The module docstring also announces the finite dimensionality of the space of sections and the existence of one step of the iterated Bertini cut of Stacks 0FH5; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/ZeroCyclesBertiniCutStep.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 3 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Chow.BertiniChain.baseRingHom_apply_eq`, `Stacks.Chow.BertiniChain.exists_cut_step`, `Stacks.Chow.BertiniChain.finiteDimensional_vanishingSections`, `Stacks.Chow.BertiniChain.globalSectionsLinearEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
