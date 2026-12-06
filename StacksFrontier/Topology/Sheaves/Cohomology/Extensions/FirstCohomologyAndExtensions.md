# Cohomology of a ringed space as cohomology of the site of opens

Module `StacksFrontier.Topology.Sheaves.Cohomology.Extensions.FirstCohomologyAndExtensions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X : Type u` be a topological space and `R` a `RingCat.{u}`-valued sheaf on its opens. For sheaves F of 𝒪_X-modules the file compares `Hfunctor R ⊤ n`, the right derived functors of F ↦ F(X) valued in abelian groups (Tag 01E3), with `SiteModules.cohomologyFunctor R n`, the right derived functors of global sections on the site of opens, valued in Γ(X, 𝒪_X)-modules (Tag 071H).

- `forgetGlobalSectionsModule` forgets Γ(X, 𝒪_X)-modules to abelian groups.
- `globalSectionsIsoSectionsTop` identifies, naturally and after forgetting, the global sections of a module sheaf (compatible families over all opens) with its sections over X.
- `cohomologyIsoSiteCohomology` is, for each n, the natural isomorphism `SiteModules.cohomologyFunctor R n ⋙ forgetGlobalSectionsModule R ≅ Hfunctor R ⊤ n`, obtained because the exact forgetful functor commutes with right derived functors computed on injective resolutions.

Compatibility with connecting maps is not shown. The module docstring announces the classification of extensions of 𝒪_X by F through H¹(X, F); the file does not contain it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/Extensions/FirstCohomologyAndExtensions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 3 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
