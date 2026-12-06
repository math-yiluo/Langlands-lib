# A monoidal structure whose tensor product is the tensor product sheaf

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalStrict`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let 𝒪 be a presheaf of commutative rings on (C,J) whose underlying ring presheaf is a sheaf. Rings and modules have the same universe. The construction uses weak sheafification of abelian groups, the identification of maps inverted by sheafification with locally bijective maps, and the sheaf-composition condition for forgetting commutativity of rings.

`Stacks.SheafOfModules.Strict.monoidalCategoryStruct` takes the tensor product sheaf as tensor and the structure module as unit. Its morphisms are transported from the localized monoidal structure by the tensor comparison isomorphisms `Stacks.SheafOfModules.tensorObjIso`. The functor `Strict.toLocalizedMonoidal` is faithful and is the identity on objects and morphisms; `Strict.inducingFunctorData` records the tensor comparison and identity unit comparison, and `Strict.monoidalCategory` is the monoidal structure induced along the functor (`CategoryTheory.Monoidal.induced`).

`Strict.tensorHom_eq` and `Strict.associator_eq` give the conjugation formulas. The unitors in `Strict.leftUnitor_eq` and `Strict.rightUnitor_eq` precompose the localized unitors with the inverse tensor comparison. The auxiliary unitor equalities remove inserted identities. The localized braiding is conjugated in `Strict.braiding`; compatibility with the faithful functor gives `Strict.braidedCategory`. The module docstring also announces a symmetric structure and conjugation formulas for the tensor object, the whiskerings and the braiding, which are not in the file. The name “Strict” concerns the chosen tensor object, not an identity associator.

References: [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA), [Tag 05NA](https://stacks.math.columbia.edu/tag/05NA), [Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/MonoidalStrict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 17 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.Strict.braiding_eq`, `Stacks.SheafOfModules.Strict.monoidalCategory_toMonoidalCategoryStruct`, `Stacks.SheafOfModules.Strict.symmetricCategory`, `Stacks.SheafOfModules.Strict.tensorObj_eq`, `Stacks.SheafOfModules.Strict.whiskerLeft_eq`, `Stacks.SheafOfModules.Strict.whiskerRight_eq`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
