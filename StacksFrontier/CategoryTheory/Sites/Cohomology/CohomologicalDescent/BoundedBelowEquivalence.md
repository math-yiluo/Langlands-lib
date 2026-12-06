# Derived pushforward of bounded-below objects with prescribed cohomology

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.CohomologicalDescent.BoundedBelowEquivalence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of ringed topoi `f : X ⟶ Y` along which degreewise pullback is exact, derived pullback commutes with placing a sheaf in degree zero (`derivedPullbackSingleFunctorObjIso`) and with taking cohomology (`derivedPullbackHomologyObjIso`). Let A and A′ be weak Serre classes of modules on `X` and on `Y` respectively, suppose ordinary pullback carries A′ into A and induces an equivalence A′ ⟶ A, and the derived unit is invertible on objects of A′ placed in degree zero. Then for every sheaf F of A, the derived counit at `F[0]` is invertible (`isIso_derivedCounit_app_singleFunctor_obj_of_exact`) and `Rf_*(F[0])` lies in `D⁺_{A′}` (`derivedCategoryBPlus_derivedPushforward_singleFunctor_obj_of_exact`); both write F as `f^*F′` with F′ in A′.

`derivedCategoryBPlus_derivedPushforward_obj_of_exact` extends the latter to every object of `D⁺_A`: `Rf_*` is triangulated, preserves lower bounds, and carries each cohomology sheaf placed in degree zero into `D⁺_{A′}`.

The module docstring announces the bounded-below derived equivalence `D⁺_{A′} ≌ D⁺_A` and the restriction of `Lf^*` to these subcategories for a flat morphism; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/BoundedBelowEquivalence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 6 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.CohomologicalDescent.derivedAdjunctionBoundedBelow`, `Stacks.Cohomology.CohomologicalDescent.derivedCategoryBPlus_derivedPullback_obj`, `Stacks.Cohomology.CohomologicalDescent.derivedCategoryBPlus_derivedPullback_obj_of_exact`, `Stacks.Cohomology.CohomologicalDescent.derivedCategoryBPlus_derivedPushforward_obj`, `Stacks.Cohomology.CohomologicalDescent.derivedPullbackEquivalence`, `Stacks.Cohomology.CohomologicalDescent.derivedPullbackEquivalenceOfExact`, `Stacks.Cohomology.CohomologicalDescent.derivedPullbackEquivalence_functor`, `Stacks.Cohomology.CohomologicalDescent.derivedPullbackEquivalence_inverse`.
- 5 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
