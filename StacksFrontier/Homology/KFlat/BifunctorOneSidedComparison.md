# Agreement of the K-flat comparison morphisms

Module `StacksFrontier.Homology.KFlat.BifunctorOneSidedComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive bifunctor `F` between abelian categories whose derived descent `derivedBifunctor` exists (the two K-flat localization instances are assumed), and for K left K-flat and L K-flat, `comparisonRight_hom_eq_comparison_hom` identifies the forward map of the one-sided comparison `comparisonRight` with that of the two-sided comparison `comparison`. Auxiliary formulas compute the localization isomorphisms after whiskering and on quotient images (`whiskerLeft_derivedBifunctorRightIso_hom`, `derivedToDerivedRightFac_hom_app`, `comparisonRightFac_hom_app`, `comparison_hom`); these express both routes through the same model-level total complex, and the proof ends with one naturality square of `derivedBifunctor`.

The module docstring announces, as its main result, the equality of the two comparisons as isomorphisms; only the equality of the forward morphisms is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KFlat/BifunctorOneSidedComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `CochainComplex.KFlatBifunctor.comparisonRight_eq_comparison`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
