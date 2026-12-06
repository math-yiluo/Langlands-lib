# Submodules defined by a monomorphism or by an open restriction

Module `StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.SubsheafRange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file first records facts about sections of an `𝒪_X`-module on a scheme: separatedness and gluing over a family of opens covering an open (`eq_of_res_eq`, `exists_glue`, from the sheaf condition of the underlying abelian sheaf), and that a morphism bijective on sections over every open is an isomorphism (`isIso_of_bijective_app`).

For a monomorphism `a : A ⟶ M` of `𝒪_X`-modules, `ofMono` is the submodule of `M` whose sections over each open are the image of `a` (`rangeObj`). Its membership condition is local (`mem_rangeObj_of_local`): local preimages are unique because `a` is injective on sections, so they glue. The factorization of `a` through its range is an isomorphism `isoOfMono : A ≅ mod (ofMono a)`, and `isoOfMono_hom_comp` says that it commutes with the inclusions into `M`.

For an open `V` and a submodule `N` of `M.restrict V.ι`, `push V N` is the submodule of sections of `M` whose restriction to the part of their domain in `V` belongs to `N` (`mem_push_iff`); it imposes no condition off `V`. `pushRestrictIso` identifies `N` with the restriction of `push V N` to `V`.

For submodules `N ≤ N'` of `M`, `inclusion` is the inclusion morphism, and `isIso_restrict_inclusion` says that its restriction to an open `W` is an isomorphism when `N'` is contained in `N` over the opens inside `W`. Finally, for a submodule `B` of `M`: `le_push_of_le_image` gives `B ≤ push V N` over every open inside `W` if `B` is contained in `N` over the opens `V.ι ''ᵁ W'` lying in `W`; `push_le_of_le_image` gives `push V N ≤ B` over the opens inside `V` if `N` is contained in `B` over all opens of `V`.

The intersection of submodules used with these results in the module docstring is `inter` from the imported `SubsheafGluing`; the name `inter_obj_eq_right` in the docstring stands for `inter_obj_of_le_right`, declared there.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/SubsheafRange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 58 declarations of the source file 53 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.Subsheaf.inclusion_comp`, `Stacks.AlgebraicGeometry.Subsheaf.modι_app`, `Stacks.AlgebraicGeometry.Subsheaf.ofMono_obj`, `Stacks.AlgebraicGeometry.Subsheaf.pushRestrictIso_hom_comp`, `Stacks.AlgebraicGeometry.Subsheaf.res_restrict_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
