# The action of R(V) on sections over a smaller open

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechOfSheavesOfModules.SliceScalarAction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a topological space X, I a sheaf of R-modules and W ≤ V opens (`h`). `topSliceHom V h` is the unique morphism of the opposite of `Over V` from the terminal object `Over.mk (𝟙 V)` to `Over.mk (homOfLE h)`.

- `hom_map_topSliceHom`: the ring map R(V) → R(W) that `R.over V` assigns to `topSliceHom V h` is the restriction map of R.
- `hom_map_topSliceHom_self`: for W ≤ W it is the identity of R(W).
- `smul_restrictScalars_of_hom_eq`: for ring maps f = g : S → T and a T-module M, an element r of S acts on M, through restriction of scalars along f, as g r.
- `smul_sectionsModuleOfLE`: for a in R(V) and a section x of I over W, the action a • x for the module structure `sectionsModuleOfLE V I h` is the action of the restriction of a to W for `sectionsModuleOfLE W I (le_refl W)`.

The module docstring also announces this last statement against the `ModuleCat` action of R(W); that form is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechOfSheavesOfModules/SliceScalarAction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.CechSheaf.smul_sectionsModuleOfLE_val`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
