# Monoidal functors on homotopy categories and K-flat objects

Module `StacksFrontier.Homology.DerivedCategory.Monoidal.MapDerivedCategoryMonoidal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An additive monoidal functor between the stipulated monoidal abelian categories induces a monoidal functor on cochain complexes with total tensor, using the needed compatibility with the coproducts forming totals. The file equips the induced functor `F.mapHomotopyCategory` on homotopy categories with a monoidal structure, `Functor.mapHomotopyCategoryMonoidal` for `homotopyMonoidal` on each side, by descent along the localization at homotopy equivalences (`Localization.Monoidal.functorMonoidalOfComp`). If the functor takes K-flat complexes to K-flat complexes, `Functor.kFlatLift` restricts it to the corresponding full subcategories and `Functor.kFlatLiftMonoidal` gives the monoidal structure there. The module docstring announces that `F.mapDerivedCategory` is monoidal for the derived tensor products; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/Monoidal/MapDerivedCategoryMonoidal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 6 are kept. The 4 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.mapDerivedCategoryLifting`, `CategoryTheory.Functor.mapDerivedCategoryLocalized`, `CategoryTheory.Functor.mapDerivedCategoryLocalizedMonoidal`, `CategoryTheory.Functor.mapDerivedCategoryMonoidal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
