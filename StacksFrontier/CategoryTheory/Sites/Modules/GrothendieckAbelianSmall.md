# Grothendieck abelian module categories in a chosen universe

Module `StacksFrontier.CategoryTheory.Sites.Modules.GrothendieckAbelianSmall`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

When the object, arrow and coefficient universes are bounded by the chosen section universe, presheaf and sheaf module categories with sections in that universe `v` are locally `v`-small (`locallySmall_presheafOfModules`, `locallySmall_sheafOfModules`) and Grothendieck abelian (`isGrothendieckAbelian_presheafOfModules`, `isGrothendieckAbelian_sheafOfModules`); the bounds are `UnivLE` hypotheses. The construction shrinks the representable basis and the coefficient rings into it. The resulting finitely supported coefficient modules have restriction maps given by precomposing basis arrows and restricting coefficients. A section of any module specifies a map out of this generator via its restrictions, and evaluation on the identity generator recovers the section. Thus the generator family `generators`, indexed by `Shrink.{v} C`, is separating (`generators_isSeparating`), and its coproduct is a separator (`hasSeparator_presheafOfModules`). Exactness of filtered colimits descends from abelian presheaves; exact sheafification transfers the Grothendieck abelian property to sheaf modules, assuming `HasSheafify J AddCommGrpCat.{v}` and `J.WEqualsLocallyBijective AddCommGrpCat.{v}`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/GrothendieckAbelianSmall.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 43 declarations of the source file 42 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.Small.basisDown_injective`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
