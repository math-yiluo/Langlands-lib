# Restriction of the presheaves of cohomology

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.CohomologyPresheafRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A morphism `g : U' ⟶ U` of a site induces `freeYonedaSheafMap J g` between the free abelian sheaves `freeYonedaSheaf J U'` and `freeYonedaSheaf J U`; precomposition with it restricts the corresponding sections from `U` to `U'` (`freeYonedaSheafHomEquiv_freeYonedaSheafMap_comp`).

For a continuous functor `G : C ⥤ D` of sites, `freeYonedaSheafUnit` is the canonical morphism from the free abelian sheaf on `U` to the restriction `G^*` of the free abelian sheaf on `G U`, natural in `U` (`freeYonedaSheafUnit_naturality`). Composition with it is a bijection from morphisms out of the free abelian sheaf on `G U` into a sheaf `M` on `D` to morphisms into `G^* M` (`bijective_freeYonedaSheafUnit_comp`), since both sets are the sections of `M` over `G U`.

Assume that `G^*` on abelian sheaves preserves finite limits, finite colimits and injective objects, that abelian sheaves on `D` have enough injectives, and that both sheaf categories have `Ext`-groups in a universe `w`. Then `cohomologyPresheafRestrictionIso` is an isomorphism of presheaves on `C`, `G.op ⋙ Hⁿ(-, M) ≅ Hⁿ(-, G^* M)`, for every abelian sheaf `M` on `D` and every `n`. Its components are the maps of `Ext`-groups along the exact functor `G^*` followed by precomposition with `freeYonedaSheafUnit`; naturality in `U` follows from `freeYonedaSheafUnit_naturality`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ChangeOfTopology/CohomologyPresheafRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
