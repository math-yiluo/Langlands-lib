# Constructing and gluing maps by their action on sections

Module `StacksFrontier.AlgebraicGeometry.ModuleLimits.HomGlue`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For sheaves of modules `M`, `N` on a scheme `X`:

- `homOfSections`: a family of maps `g U : Γ(M, U) → Γ(N, U)`, one for every open `U`, each additive and `Γ(X, U)`-homogeneous and commuting with restriction, defines a morphism `M ⟶ N` whose action on sections is `g U` (`homOfSections_app`, by `rfl`).
- `exists_hom_app_eq_of_cover` (Zariski glueing): given opens `W a` (`a : ι`, `ι : Type u`) covering `X` and, for each `a` and each open `U ≤ W a`, a map `t a U` that is additive, homogeneous and compatible with restriction inside `W a`, with `t a U = t b U` whenever `U` lies in both `W a` and `W b`, there is `φ : M ⟶ N` with `φ.app U m = t a U h m` for every such `U`. For a fixed open `U` and section `m`, the values on the opens `U ⊓ W a` are compatible and glue uniquely in `N` (`TopCat.Sheaf.existsUnique_gluing'`); additivity, homogeneity and compatibility with restriction of the glued maps follow from the uniqueness of the gluing, and `homOfSections` assembles them. `presheaf_map_homOfLE_comp` (restricting twice is restricting once) is a helper.

The module docstring also announces the uniqueness half (two morphisms that agree on sections over every open contained in a member of the covering are equal); the file does not hold it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ModuleLimits/HomGlue.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ModuleLimits.hom_ext_of_app_eq_of_cover`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
