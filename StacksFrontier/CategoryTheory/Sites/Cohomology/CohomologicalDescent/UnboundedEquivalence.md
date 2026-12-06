# Derived pullback and cohomology under exact pullback

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.CohomologicalDescent.UnboundedEquivalence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f be a morphism of ringed topoi along which ordinary pullback `f^*` is exact. Then derived pullback is naturally isomorphic to the functor induced by `f^*` on derived categories (`derivedPullbackNatIso`, by uniqueness of left derived functors), so `H^q(Lf^*-) ≅ f^*H^q(-)` naturally (`derivedPullbackCompHomologyFunctorIso`). If `f^*` carries a module class A′ into A, then `Lf^*` carries `D_{A′}` into `D_A` (`derivedCategoryB_derivedPullback_obj_of_exact`).

Suppose moreover `f^*` induces an equivalence A′ ⟶ A and the derived unit is invertible on objects of A′ placed in degree zero. Then for F in A, `Rf_*(F[0])` lies in degrees ≤ 0 (`isLE_derivedPushforward_singleFunctor_obj_of_exact`), being `F′[0]` for the F′ in A′ with `f^*F′ ≅ F`. The equivalence alone (without the unit condition) also makes `f^*` reflect isomorphisms between objects of A′ (`isIso_of_isIso_pullbackTopos_map`).

The module docstring announces the unbounded derived equivalence `D_{A′} ≌ D_A` and the results leading to it; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/UnboundedEquivalence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 5 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.CohomologicalDescent.derivedAdjunctionUnbounded`, `Stacks.Cohomology.CohomologicalDescent.derivedCategoryB_derivedPullback_obj`, `Stacks.Cohomology.CohomologicalDescent.derivedCategoryB_derivedPushforward_obj`, `Stacks.Cohomology.CohomologicalDescent.derivedPullbackEquivalenceUnbounded`, `Stacks.Cohomology.CohomologicalDescent.derivedPullbackEquivalenceUnboundedOfExact`, `Stacks.Cohomology.CohomologicalDescent.derivedPullbackEquivalenceUnbounded_functor`, `Stacks.Cohomology.CohomologicalDescent.derivedPullbackEquivalenceUnbounded_inverse`, `Stacks.Cohomology.CohomologicalDescent.isIso_derivedCounit_app_of_derivedCategoryB_of_exact`, `Stacks.Cohomology.CohomologicalDescent.isIso_derivedUnit_app_of_derivedCategoryB_of_exact`.
- 7 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
