# Gluing submodule sheaves on opens

Module `StacksFrontier.AlgebraicGeometry.SubmoduleGlueOpens.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of modules F on X, opens `W_i`, and submodules `N_i ⊆ F`, `IsGlued` tests a section over U by requiring its restriction to `U ∩ W_i` to lie in `N_i(U ∩ W_i)` for every i. These sections form `localGlue` on each U and the submodule sheaf `glue`, without an agreement hypothesis. The restrictions preserve the conditions, which are local on each `U ∩ W_i` by the sheaf condition for `N_i`.

The predicate `Agree` asks that `N_i(V) = N_j(V)` on every open `V ⊆ W_i ∩ W_j`. Under this hypothesis, `glue_obj_of_le` identifies the glued sections over `U ⊆ W_j` with `N_j(U)`, using overlap agreement to check the other conditions on `U ∩ W_i`. The opens need not cover X for these assertions.

The module docstring also announces a local-to-global membership criterion and transfers of finiteness and compatibility of sections from the pieces to the glue; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SubmoduleGlueOpens/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 8 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.SubmoduleGlueOpens.finite_sections_glue_of_le`, `Stacks.AlgebraicGeometry.SubmoduleGlueOpens.glue_obj`, `Stacks.AlgebraicGeometry.SubmoduleGlueOpens.mem_glue_iff`, `Stacks.AlgebraicGeometry.SubmoduleGlueOpens.mem_glue_of_cover`, `Stacks.AlgebraicGeometry.SubmoduleGlueOpens.mem_localGlue_iff`, `Stacks.AlgebraicGeometry.SubmoduleGlueOpens.sections`, `Stacks.AlgebraicGeometry.SubmoduleGlueOpens.sections_glue_of_le`, `Stacks.AlgebraicGeometry.SubmoduleGlueOpens.span_sections_glue_of_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
