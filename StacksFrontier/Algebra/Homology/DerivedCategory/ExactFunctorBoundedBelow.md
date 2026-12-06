# Exact functors on bounded below derived categories

Module `StacksFrontier.Algebra.Homology.DerivedCategory.ExactFunctorBoundedBelow`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive exact functor F : A ⥤ B between abelian categories with chosen derived categories, `CategoryTheory.Functor.stacksMapDerivedCategoryPlus` restricts the unbounded derived action to D⁺. The comparison `stacksMapDerivedCategoryPlusFactorsh` identifies this action, after bounded below localization, with applying F degreewise on the homotopy category and then localizing. This restricts the unbounded comparison to bounded below objects.

If A has enough injectives and F is additive and preserves homology, `isIso_rightDerivedFunctorPlusUnit_of_preservesHomology` shows that the unit of its total right derivation on D⁺ is invertible: F takes quasi-isomorphisms of complexes to quasi-isomorphisms. These are separate statements with separate hypotheses; the second does not use exactness. The module docstring also describes compatibility of right derivation with postcomposition, the action of natural transformations on bounded below homotopy categories and an induced adjunction of derived functors; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/ExactFunctorBoundedBelow.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 3 are kept. The 6 left out are not needed by the results for which the extract is made: `CategoryTheory.Adjunction.mapHomotopyCategoryPlus`, `CategoryTheory.Adjunction.rightDerivedFunctorPlus`, `CategoryTheory.Functor.isRightDerivedFunctor_postcomp`, `CategoryTheory.Functor.mapDerivedCategoryPlusLifting`, `CategoryTheory.Functor.mapHomotopyCategoryPlusIdComparison`, `CategoryTheory.Functor.mapHomotopyCategoryPlusNatTrans`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Functor.mapDerivedCategoryPlus` is `CategoryTheory.Functor.stacksMapDerivedCategoryPlus` here; `CategoryTheory.Functor.mapDerivedCategoryPlusFactorsh` is `CategoryTheory.Functor.stacksMapDerivedCategoryPlusFactorsh` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
