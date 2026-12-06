# Shifts, triangles, and comparisons for derived pullback

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPullback.DerivedPullbackOfRingedTopoi`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For complexes of modules on a ringed topos, the resolution class `IsKFlat` includes termwise flatness as well as K-flatness. `isKFlat_mappingCone` preserves this class under cones: K-flatness follows from the mapping-cone triangle and flatness termwise from the biproduct formula for the cone.

When the left derived pullback exists, `derivedPullback_commShift` and `derivedPullbackComparisonCommShift` transport shift compatibility by the derived universal property. Assuming degreewise pullback inverts quasi-isomorphisms between complexes in the resolution class, `isIso_derivedPullbackComparison_app_of_kFlat_of_flat` computes it by ordinary pullback on such complexes, and `isIso_derivedPullbackComparison_app_of_boundedAbove_of_flat` applies to strictly bounded-above complexes of flat terms. `derivedPullback_isTriangulated` uses the cone-closed resolution class and preservation of mapping-cone triangles by degreewise pullback. Exact degreewise pullback is a sufficient condition for the inversion hypothesis (`pullbackInvertsQuasiIso_isKFlat_of_exact`).

`isGE_derivedPushforward_obj_of_adjunction` takes the derived adjunction and preservation of upper cohomological bounds by its triangulated left adjoint as hypotheses and deduces preservation of lower bounds by the right adjoint, by orthogonality.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06YY](https://stacks.math.columbia.edu/tag/06YY) | `derivedPullback_commShift` | compatibility with shifts |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackOfRingedTopoi.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Sheaves.RingedToposDerivedPullback.isFlat_biprod`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
