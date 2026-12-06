# Coproduct presheaf on forgetting a slice

Module `StacksFrontier.CategoryTheory.Sites.Localization.LowerShriekCoproducts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a presheaf `G : (Over U)ᵒᵖ ⥤ Type v` on `C/U`, with `v` the morphism universe of `C`, `OverShriek.presheaf G` takes `V` to `Σ φ : V ⟶ U, G(V →φ U)`, the coproduct of the sets `G(V →φ U)`. Restriction along `g : W ⟶ V` sends `(φ, s)` to `(g ≫ φ, s')`, where `s'` is the restriction of `s` along the corresponding morphism of `C/U` (`presheaf_map_apply_fst` records the first component). The equality lemmas `sigmaMk_eq`, `sigmaMk_eq_self` and `sigmaMk_eq_comp` handle the transport in the index when checking identities and composition. `presheafFunctor` makes the construction a functor from presheaves on `C/U` to presheaves on `C`, applying a transformation on each summand and leaving its index fixed. This is a presheaf construction only: the module docstring announces the universal property of the coproduct presheaf and the sheaf-level formula of Stacks 03CD, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Localization/LowerShriekCoproducts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 7 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
