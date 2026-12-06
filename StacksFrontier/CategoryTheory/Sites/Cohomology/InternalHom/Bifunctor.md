# The internal Hom complex as a bifunctor

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.Bifunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a ringed site. The internal Hom complex of two cochain complexes of `O`-modules is contravariant in the source and covariant in the target, through the maps `homMap X k m`, which act on sections by pre- and postcomposition (`cochainConj`).

- `cochainConj_comp`: conjugating a cochain by `k`, `m` and then by `k'`, `m'` is conjugating by `k' ≫ k` and `m ≫ m'`.
- `homMap_comp`: `homMap X k m ≫ homMap X k' m' = homMap X (k' ≫ k) (m ≫ m')`, proved on sections through `sectionsEquiv`, where it is `cochainConj_comp`. Both lemmas hold at arbitrary site and module universes; `comp_val_app_apply'` evaluates a composite of morphisms on a section.
- `sheafHomComplexBifunctor`: for `X : RingedSite.{u, u, u}`, the internal Hom complex as a functor `Ch(O)ᵒᵖ ⥤ Ch(O) ⥤ Ch(O)`, where `Ch(O)` is the category of `ℤ`-indexed cochain complexes of `O`-modules (not the homotopy category). Its functor laws and naturality come from `homMap_comp` and the identity law `homMap_id` of another file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/Bifunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor_map_app`, `AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor_obj_map`, `AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor_obj_obj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
