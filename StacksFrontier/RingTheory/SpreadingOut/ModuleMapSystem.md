# Spreading out a linear map in a directed system

Module `StacksFrontier.RingTheory.SpreadingOut.ModuleMapSystem`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `S = colim_i Bᵢ` for a nonempty directed system of commutative rings. For an `S`-linear map `u : M → N` of finitely presented modules, `SpreadingOut.exists_module_map_system_of_isColimit` constructs `Bᵢ`-linear models `uᵢ : Mᵢ → Nᵢ` on a tail `{i // l ≤ i}` of the system. The stage modules are finite, their transition maps exhibit base change (`M_j = Mᵢ ⊗_{Bᵢ} B_j`), and the colimits of the stage modules, as additive groups, are `M` and `N` with the stage maps inducing `u`.

In the namespace `SpreadingOut`, `matMap` is the linear map `A^{⊕n} → A^{⊕n'}` with a given matrix; `mapQuot` descends it to presented modules when the source relations land in the span of the target relations; `relQuotNatTrans` assembles the maps `mapQuot` into a map of module systems. The proof lifts the two finite presentations, a matrix for `u` and the coefficients certifying that relations are preserved to a common stage, then enlarges it until the finitely many relation equations hold. `injective_of_forall_exists_ge_injective`: if the stage maps are injective at cofinally many stages, then `u` is injective; a representative is moved to a stage where its image is zero, then to an injective stage.

`RingHom.EssentiallyOfFinitePresentation.exists_isColimit_essFiniteType_module_map`: for a local homomorphism `R → S` of local rings, essentially of finite presentation, it supplies a directed system of local homomorphisms `Aᵢ → Bᵢ` of local rings with colimit `R → S` and local structure maps, together with the module-map data above. The `Aᵢ` are essentially of finite type over `ℤ`, the `Bᵢ` essentially of finite type over `Aᵢ`, and each `B_j` is a localization at a prime of the pushout `Bᵢ ⊗_{Aᵢ} A_j`. All stage data are in one universe.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/SpreadingOut/ModuleMapSystem.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 16 are kept. The 2 left out are not needed by the results for which the extract is made: `SpreadingOut.mapQuot_mk`, `SpreadingOut.relQuotNatTrans_app_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
