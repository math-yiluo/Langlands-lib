# Composing right derived functors on K-injective models

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.DerivedDirectImageAndRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For additive functors `F : A ⥤ B` and `G : B ⥤ C` between abelian categories with derived categories, `A` Grothendieck abelian, `isRightDerivedFunctor_comp_of_kInjectives` gives a criterion for the composite `RF ⋙ RG` of functors `RF : D(A) ⥤ D(B)` and `RG : D(B) ⥤ D(C)`, with comparisons `αF` and `αG` from the degreewise functors on homotopy categories, to be a right derived functor of the composite of the degreewise functors with respect to quasi-isomorphisms. The comparison `αF` must be invertible on K-injective complexes of `A`, and `αG` on their images under the degreewise extension of `F`. The proof shows that the composite comparison is then invertible on K-injective complexes and applies the K-injective criterion `rightDerived_of_kInjectives`. The module docstring announces the comparison of derived direct image with restriction to a localized site (Tag 0D6G) and its auxiliary results, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Localization/DerivedDirectImageAndRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 1 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
