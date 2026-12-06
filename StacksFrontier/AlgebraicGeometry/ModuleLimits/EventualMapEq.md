# Checking equality of module maps on an open cover

Module `StacksFrontier.AlgebraicGeometry.ModuleLimits.EventualMapEq`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`hom_ext_of_restrict_cover`: two morphisms `φ ψ : M ⟶ N` of sheaves of modules on a scheme `X` are equal if, for a family of opens `W a` covering `X`, their images under `Scheme.Modules.restrictFunctor (W a).ι` agree for every `a`. Equality of the restricted maps gives `φ.app V = ψ.app V` for every open `V ≤ W a`, through `image_preimage_of_le` (`W.ι ''ᵁ (W.ι ⁻¹ᵁ V) = V` for `V ≤ W`); compatibility of a morphism with restriction of sections (`Hom_app_presheaf_map`) and separatedness of the sheaf `N` then give equality over every open.

The module docstring announces eventual equality at a stage of a cofiltered limit of morphisms of finitely presented modules (Tag 01ZR (3)) and a lemma on restriction of finite presentation; the file holds neither, and the variables `D` and `c` of its two sections are unused.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ModuleLimits/EventualMapEq.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 3 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ModuleLimits.exists_over_pullback_restrict_map_eq`, `Stacks.AlgebraicGeometry.ModuleLimits.exists_pullback_map_eq_of_isLimit`, `Stacks.AlgebraicGeometry.ModuleLimits.exists_pullback_map_eq_of_isLimit'`, `Stacks.AlgebraicGeometry.ModuleLimits.isFinitePresentation_restrict`, `Stacks.AlgebraicGeometry.ModuleLimits.map_eq_of_natIso`, `Stacks.AlgebraicGeometry.ModuleLimits.pullback_map_eq_of_precomp`, `Stacks.AlgebraicGeometry.ModuleLimits.restrict_pullback_map_eq_iff`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
