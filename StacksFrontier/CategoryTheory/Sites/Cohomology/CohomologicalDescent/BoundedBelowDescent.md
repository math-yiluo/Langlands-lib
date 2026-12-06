# Testing the derived counit on cohomology sheaves

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.CohomologicalDescent.BoundedBelowDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of ringed topoi along which degreewise pullback is exact, the derived pullback is computed degreewise (`isIso_derivedPullbackComparison`, `derivedPullbackObjIso`). It preserves both cohomological bounds (`isGE_derivedPullback_obj`, `isLE_derivedPullback_obj`), and the right derived pushforward preserves lower bounds (`isGE_derivedPushforward_obj`, by adjunction).

`isIso_derivedCounit_app_of_isIso_homology` (Tag 0D7S): let f be flat, with its underlying functor a morphism of sites, so that pullback is exact. If K is bounded below and the counit `Lf^*Rf_*H^q(K) ⟶ H^q(K)` is invertible for every q, each cohomology sheaf placed in degree zero, then the counit at K is invertible. The proof applies the bounded-below comparison criterion `NatTrans.isIso_app_of_isGE` to the counit of the triangulated derived adjunction, using the lower-bound properties above.

The module docstring also announces the dual statement for the unit, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0D7S](https://stacks.math.columbia.edu/tag/0D7S) | `isIso_derivedCounit_app_of_isIso_homology` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/BoundedBelowDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.CohomologicalDescent.isIso_derivedUnit_app_of_isIso_homology`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
