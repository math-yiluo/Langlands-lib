# Comparing higher direct image with underlying abelian sheaves

Module `StacksFrontier.AlgebraicGeometry.HigherDirectImage.ModuleAbelianComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes `f : X ⟶ Y` and a degree p ∈ ℕ, `Stacks.AlgebraicGeometry.HigherDirectImage.rightDerivedPushforwardToSheafIso` is a natural isomorphism between two functors on 𝒪_X-modules: the p-th right derived functor of `Scheme.Modules.pushforward f` followed by forgetting to abelian sheaves, and forgetting to abelian sheaves followed by the p-th right derived functor of the direct image of abelian sheaves along `Opens.map f.base`. It is defined as the site-level comparison `Stacks.Cohomology.SiteModulePushforward.rightDerivedPushforwardToSheafIso`, taken at the Zariski sites of Y and X, the functor `Opens.map f.base` and the map of structure sheaves `f.toRingCatSheafHom`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HigherDirectImage/ModuleAbelianComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
