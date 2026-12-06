# Unbounded cohomological descent under relative bounds

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.CohomologicalDescent.UnboundedEquivalenceRelativeSituation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`derivedPullbackEquivalenceUnboundedRelative` (Tag 0D7W): let f be a flat morphism of ringed sites, A and A′ weak Serre classes of modules on the source and target such that ordinary pullback carries A′ into A and induces an equivalence A′ ⟶ A, and the derived unit is invertible on objects of A′ placed in degree zero. Assume the standing Olsson–Laszlo hypothesis for the source site and A (a locally covering class with cofinal coverings and degree bounds for the vanishing of cohomology of A), and the relative hypothesis, which bounds the cohomology of A over the images under f of the members of cofinal coverings on the target. Then there is an equivalence `D_{A′} ≌ D_A` of the unbounded derived subcategories with cohomology in A′ and A, built from derived pullback and derived pushforward.

The construction first works over a truncation hypothesis: `Hʲ(Rf_*K) ⟶ Hʲ(Rf_*(τ_{≥ -n}K))` is invertible for K in `D_A` and `j ≥ -n`. Together with the bounded-below results, this gives that `Rf_*` preserves the cohomology conditions (`derivedCategoryB_derivedPushforward_obj_of_truncation`), that the counit and unit are invertible (`isIso_derivedCounit_app_of_derivedCategoryB_of_truncation`, `isIso_derivedUnit_app_of_derivedCategoryB_of_truncation`, given the counit on `D⁺_A`), the restricted adjunction `derivedAdjunctionUnboundedOfTruncation` and the equivalence `derivedPullbackEquivalenceUnboundedOfTruncation`. The two standing hypotheses supply the truncation comparison (`isIso_homology_derivedPushforward_truncGEπ_relative`, the flat form of Tag 0D6W with N = 0, where `Rᵖf_*F = 0` for p > 0 and F in A comes from the equivalence and the unit hypothesis), and Tag 0D7S supplies the counit on `D⁺_A`.

The module docstring also announces lemmas identifying the functors of the equivalence and the two restriction statements under the relative hypotheses; they are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0D7W](https://stacks.math.columbia.edu/tag/0D7W) | `derivedPullbackEquivalenceUnboundedRelative` | equivalence |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/UnboundedEquivalenceRelativeSituation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 8 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.CohomologicalDescent.derivedCategoryB_derivedPullback_obj_relative`, `Stacks.Cohomology.CohomologicalDescent.derivedCategoryB_derivedPushforward_obj_relative`, `Stacks.Cohomology.CohomologicalDescent.derivedPullbackEquivalenceUnboundedRelative_functor`, `Stacks.Cohomology.CohomologicalDescent.derivedPullbackEquivalenceUnboundedRelative_inverse`.
- 7 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
