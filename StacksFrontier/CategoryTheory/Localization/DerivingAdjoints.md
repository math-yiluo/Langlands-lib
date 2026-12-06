# Deriving an adjunction across localizations

Module `StacksFrontier.CategoryTheory.Localization.DerivingAdjoints`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`CategoryTheory.Adjunction.exists_derived_of_isRightDerivedValueAt_of_isLeftDerivedValueAt` (Tag 09T5) takes an adjunction `adj : G ⊣ F` with `F : D ⥤ D'`, morphism properties S of D with a left calculus of fractions and S′ of D′ with a right calculus of fractions, localization functors `Q : D ⥤ SD` and `Q' : D' ⥤ SD'`, and functors `RF : SD ⥤ SD'` with `β : F ⋙ Q' ⟶ Q ⋙ RF` and `LG : SD' ⥤ SD` with `α : Q' ⋙ LG ⟶ G ⋙ Q`. The hypotheses say that these compute the derived values: for every K the ind-object `(s : K ⟶ I) ↦ Q'(F(I))` is essentially constant with value isomorphic to `RF(Q(K))`, the coprojections being induced by β, and dually for LG with pro-objects and α. The conclusion is an adjunction `LG ⊣ RF` whose unit and counit are compatible with α, β and the unit and counit of adj.

The proof shows that a value of this kind exhibits RF, resp. LG, as a pointwise left, resp. right, Kan extension along Q, resp. Q′: the value is a retract of a term of the diagram, and the calculus of fractions reduces an arbitrary index of the Kan extension to an index of the ind- or pro-object. Since a retract survives any functor, the same holds for `RF ⋙ LG` and `LG ⋙ RF`, and Mathlib's `Adjunction.derived` then gives the adjunction and the two compatibilities.

For an adjunction of additive functors between preadditive categories, `mapHomologicalComplexAdjunction` is the induced adjunction on homological complexes of shape c, with unit and counit taken degreewise, and `mapHomotopyCategoryAdjunction` the induced adjunction on homotopy categories.

The module docstring also announces the pointwise bijection `Hom(M, RF(K)) ≅ Hom(LG(M), K)` (Tags 0FND, 0DVC), its version between derived categories of abelian categories, and its characterisation by fractions; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09T5](https://stacks.math.columbia.edu/tag/09T5) | `exists_derived_of_isRightDerivedValueAt_of_isLeftDerivedValueAt` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Localization/DerivingAdjoints.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 64 declarations of the source file 25 are kept. The 39 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 6 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
