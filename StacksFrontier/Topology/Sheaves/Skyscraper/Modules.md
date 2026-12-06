# Skyscraper sheaves of modules and stalks

Module `StacksFrontier.Topology.Sheaves.Skyscraper.Modules`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space, 𝒪 a presheaf of commutative rings on X, z a point and V an 𝒪_z-module, everything in one universe u. The skyscraper i_{z,*}V has sections V over an open containing z and zero otherwise, 𝒪(U) acting through the germ map at z. The file constructs it and proves Hom_𝒪(ℱ, i_{z,*}V) ≃ Hom_{𝒪_z}(ℱ_z, V) as a bijection of hom sets, for presheaves and for sheaves of modules.

## Main definitions and results

All names are in `Stacks.Modules`.

- `skyscraperAbPresheaf z V` has sections over U the functions `PLift (z ∈ U) → V`; restriction precomposes with the inclusion of membership proofs (`skyscraperAbPresheaf_map_apply`). `skyscraperAbPresheaf_isSheaf`: it is a sheaf. `skyscraperAbStalkEval` maps its stalk at z to V by evaluating at the membership proof (`skyscraperAbStalkEval_germ`), as the map out of the colimit given by the cocone `skyscraperAbStalkCocone`.
- `skyscraperModuleSections` is the 𝒪(U)-module structure on sections, through the germ map (`skyscraperModuleSections_smul_apply`); `skyscraperPresheaf O z V` is the skyscraper as a presheaf of 𝒪-modules, with underlying presheaf `skyscraperAbPresheaf` (`skyscraperPresheaf_presheaf`).
- `skyscraperPresheafHom` sends an 𝒪_z-linear map φ : G_z ⟶ V to the morphism s ↦ φ(germ of s); `stalkMapOfSkyscraperPresheafHom`, built from `skyscraperStalkMapAux` with its lemmas `skyscraperStalkMapAux_germ` and `skyscraperStalkMapAux_smul`, goes back. `skyscraperPresheafHomEquiv` is the bijection (G ⟶ `skyscraperPresheaf O z V`) ≃ (G_z →ₗ[𝒪_z] V) for a presheaf of modules G.
- `skyscraperPresheafMap` is functoriality in V; `stalkLinearMap` and `stalkLinearMap_germ` give the 𝒪_z-linear map on stalks of a morphism of presheaves of modules; `stalkPresheafFunctor` and `skyscraperPresheafFunctor` are the stalk at z and the skyscraper as functors between presheaves of 𝒪-modules and 𝒪_z-modules.
- For a sheaf of commutative rings R, `skyscraper R z V` is the skyscraper as a sheaf of modules (Tag 009A (4)). `stalkModule` is the 𝒪_z-module structure on the stalk of a sheaf of modules, `homValEquiv` identifies morphisms of sheaves of modules with morphisms of the underlying presheaves, and `skyscraperHomEquiv` is the bijection (G ⟶ `skyscraper R z V`) ≃ (G_z →ₗ V) for a sheaf of modules G (Tag 009C), with inverse described by `skyscraperHomEquiv_symm_app_apply`.

Both directions of the bijection are computed on germs; every element of a stalk is a germ, and every scalar of 𝒪_z is the germ of a section, which gives linearity. The sheaf condition glues by taking the value on any member of the cover containing z.

## Watch for

The file has the bijections but no `Adjunction` object: naturality is not proved, and there are no sheaf-level stalk or skyscraper functors. The module docstring announces the assembled adjunctions, these functors and the predicate of being a skyscraper sheaf (Tag 009A (8)), none of which is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [009A](https://stacks.math.columbia.edu/tag/009A) | `skyscraper` | (4) |
| [009C](https://stacks.math.columbia.edu/tag/009C) | `skyscraperHomEquiv` | sheaves of modules |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Skyscraper/Modules.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 36 declarations of the source file 27 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.Modules.IsSkyscraperSheaf`, `Stacks.Modules.isSkyscraperSheaf_skyscraper`, `Stacks.Modules.skyscraperFunctor`, `Stacks.Modules.skyscraperHomEquiv_germ`, `Stacks.Modules.skyscraperPresheafHom_app_apply`, `Stacks.Modules.skyscraperPresheafMap_app_apply`, `Stacks.Modules.stalkSheafFunctor`, `Stacks.Modules.stalkSkyscraperAdjunction`, `Stacks.Modules.stalkSkyscraperPresheafAdjunction`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
