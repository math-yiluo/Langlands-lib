# Section functors for modules on schemes

Module `StacksFrontier.AlgebraicGeometry.ModuleGlobalSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X and an open U, `AlgebraicGeometry.sectionsOn X U` is evaluation of `SheafOfModules` at U: it sends a sheaf of `𝒪_X`-modules to its sections over U, as a module over Γ(X, U), and a morphism to its action on sections (`sectionsOn_obj`, `sectionsOn_map_apply`). It is additive (`sectionsOn_additive`), since addition is computed on each open. On the whole scheme this is the global-sections functor `AlgebraicGeometry.moduleGlobalSections` to modules over Γ(X, ⊤), which is additive and preserves finite limits (`moduleGlobalSections_additive`, `moduleGlobalSections_preservesFiniteLimits`), the latter because evaluation of sheaves of modules preserves them. No exactness beyond finite-limit preservation is asserted.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ModuleGlobalSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
