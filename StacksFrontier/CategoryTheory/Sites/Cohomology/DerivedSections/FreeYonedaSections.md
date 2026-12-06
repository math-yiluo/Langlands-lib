# The free abelian sheaf represents sections

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedSections.FreeYonedaSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an object U of a site (C, J) with `HasSheafify J AddCommGrpCat`, `freeYoneda` is the sheafification of the free abelian presheaf on the representable presheaf of U. `sectionsEquiv` and its additive form `sectionsAddEquiv` identify morphisms from this sheaf to an abelian sheaf F with the sections F(U), as the composite of the sheafification adjunction, the free-forgetful adjunction whiskered into presheaves, and the Yoneda lemma. `gen` is the section corresponding to the identity, and `sectionsEquiv_eq_app_gen` says that a morphism corresponds to its value on `gen`. The identification is natural in F (`sectionsEquiv_naturality`) and in U: precomposition with the map induced by V ⟶ U is restriction (`sectionsEquiv_naturality_left`).

Given `HasExt` for abelian sheaves, `extSectionsAddEquiv` identifies `Ext⁰` out of the free sheaf on U with F(U) through `Ext.addEquiv₀`, and `cohomologyPresheafIsoSections` assembles these into an isomorphism from Mathlib's degree-zero cohomology presheaf `F.cohomologyPresheaf 0` to the underlying presheaf of F.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedSections/FreeYonedaSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 13 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.FreeYoneda.addEquiv₀_comp_mk₀`, `Stacks.Cohomology.FreeYoneda.cohomologyPresheafFunctor_map_app_apply`, `Stacks.Cohomology.FreeYoneda.cohomologyPresheaf_map_apply`, `Stacks.Cohomology.FreeYoneda.extSectionsAddEquiv_naturality`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
