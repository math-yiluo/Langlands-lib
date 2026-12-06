# Locally bijective maps on a small site

Module `StacksFrontier.CategoryTheory.Sites.SmallSiteSheafification`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `smallSiteWEqualsLocallyBijective` identifies the morphisms of abelian presheaves inverted by sheafification on a small site with the locally bijective morphisms. It is stated for `AddCommGrpCat` in the universe of the site and proved by instance search (`inferInstance`); despite the module docstring, it is a theorem, not an instance. The module docstring also announces the existence of sheafification of abelian presheaves on a small site, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/SmallSiteSheafification.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `CategoryTheory.smallSiteHasSheafify`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
