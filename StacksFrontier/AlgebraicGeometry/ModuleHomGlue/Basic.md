# Gluing compatible module homomorphisms on an open cover

Module `StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Compatible morphisms of sheaves of modules on the members of an open cover of a scheme determine a unique global morphism, with no hypothesis on the scheme, the cover or the modules.

In `Stacks.AlgebraicGeometry.ModuleHomGlue`, `localModuleHomOfApp` builds a `TopCat.Sheaf.LocalModuleHom` on an open U of X from additive maps Γ(M, V) ⟶ Γ(N, V) on sections over each open V ⊆ U that are Γ(X, V)-linear and compatible with restriction.

For opens `U i` covering X (the index in the scheme universe) and sheaves of `𝒪_X`-modules M and N, `existsUnique_hom_of_cover` takes local morphisms on the `U i` that agree over every open contained in two of them, and gives a unique morphism M ⟶ N inducing them on every open inside some `U i`. Its proof applies `TopCat.Sheaf.existsUnique_hom_of_localModuleHom` to the underlying presheaves of modules with the sheaf condition of N, and packages the resulting map as a morphism of sheaves. The variant `existsUnique_hom_of_cover_app` states the hypotheses and the conclusion by maps on sections, with linearity, restriction compatibility and agreement supplied separately; it is deduced from the first through `localModuleHomOfApp`.

The construction of local morphism data by restricting a global morphism, which the module docstring lists, is not in this file.

Stacks Project, Tags 00AN and 04TN.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ModuleHomGlue/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ModuleHomGlue.localModuleHomOfHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
