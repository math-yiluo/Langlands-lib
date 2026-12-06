# Restriction isomorphisms for intersections of submodules

Module `StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.SubsheafGlueProperties`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For submodules `B` and `C` of an `𝒪_X`-module `F` and an open `W`, `isIso_restrict_inclusion_inf_left` proves that the restriction to `W` of the inclusion `B ∩ C ⟶ B` is an isomorphism if `B(T) ⊆ C(T)` for every open `T ⊆ W`. The intersection equals `B` on those opens. `isIso_restrict_inclusion_inf_right` gives the analogous result on an open `V` if `C(T) ⊆ B(T)` there, for the inclusion into `C`. The containments are local and one-sided. Neither lemma asserts finite type or quasi-coherence of the intersection, although the module docstring announces both.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/SubsheafGlueProperties.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.Subsheaf.iSup_bool_ite_eq_top`, `Stacks.AlgebraicGeometry.Subsheaf.isFiniteType_inter`, `Stacks.AlgebraicGeometry.Subsheaf.isQuasicoherent_inter`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
