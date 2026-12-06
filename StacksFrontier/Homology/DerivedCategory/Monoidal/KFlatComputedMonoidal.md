# A monoidal functor computed on K-flat complexes

Module `StacksFrontier.Homology.DerivedCategory.Monoidal.KFlatComputedMonoidal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A and B be abelian monoidal categories satisfying the file's tensor hypotheses on graded objects, with braided categories of cochain complexes and derived categories, and in which every complex has a K-flat resolution by a quasi-isomorphism (`hresA`, `hresB`). Let `F : A ⥤ B` be an additive monoidal functor preserving the relevant coproducts and sending K-flat complexes to K-flat complexes (`hF`). Let `LF : D(A) ⥤ D(B)` be any functor with an isomorphism `e : kFlatQ ⋙ LF ≅ kFlatLift F hF ⋙ kFlatQ`, identifying `LF` on K-flat complexes with F applied degreewise; F need not be exact.

`CategoryTheory.Functor.kFlatComputedMonoidal` is then a strong monoidal structure on `LF` for the derived tensor products `derivedMonoidal` on both sides. It is built as follows: `kFlatComputedLocalized` is `LF` between the type synonyms carrying the localized monoidal structures, `kFlatComputedLifting` records `e` as a lifting along the localization of K-flat complexes, and `kFlatComputedLocalizedMonoidal` applies `Localization.Monoidal.functorMonoidalOfComp` to the monoidal functor `kFlatLift F hF`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/Monoidal/KFlatComputedMonoidal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
