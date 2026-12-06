# Local membership and intersections of subsheaves

Module `StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.SubsheafGluing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`res` denotes restriction of sections of an `𝒪_X`-module along an inclusion of opens and obeys the identity and composition rules (`res_self`, `res_res`). For a submodule `N` in the sense of `SheafOfModules.Submodule`, `mem_of_le` says that `N` is stable under restriction, and `mem_of_local` proves that a section over `T` lies in `N` once, for each point of `T`, its restriction to some open neighbourhood inside `T` does: this is the locality field `N.isSheaf` applied to the covering sieve of those opens.

`inter` is the sectionwise intersection of two submodules `B` and `C` of the same module, a submodule since both membership conditions are local. `inter_obj_of_le_left` identifies its sections over an open `T ⊆ W` with `B(T)` when `B(P) ⊆ C(P)` for all opens `P ⊆ W`; `inter_obj_of_le_right` identifies them with `C(T)` for `T ⊆ V` under the reverse containment on opens inside `V`. These use only the local one-sided hypotheses.

The module docstring also announces the `V`-saturation of a submodule and a gluing lemma built on it; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/SubsheafGluing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 8 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
