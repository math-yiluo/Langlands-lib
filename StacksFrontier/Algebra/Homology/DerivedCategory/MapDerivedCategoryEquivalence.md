# An equivalence induces an equivalence on derived categories

Module `StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryEquivalence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive equivalence G : C ⥤ D of abelian categories with chosen derived categories, `mapDerivedCategory_isEquivalence` shows that its degreewise induced functor D(C) ⥤ D(D) is an equivalence. The induced functor on cochain complexes is an equivalence and preserves and reflects quasi-isomorphisms by preservation of homology. The resulting equivalence of localizations agrees with the derived action by its localization comparison.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/MapDerivedCategoryEquivalence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
