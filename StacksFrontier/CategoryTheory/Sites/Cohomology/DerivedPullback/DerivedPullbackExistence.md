# Computing derived pullback on bounded-above flat complexes

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPullback.DerivedPullbackExistence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : RingedToposSiteHom X Y` (all universes equal) whose functor `f.u` is a morphism of sites, `pullbackInvertsQuasiIso_isKFlat` shows that degreewise pullback carries quasi-isomorphisms between K-flat complexes with flat terms to isomorphisms of `D(O)`; it combines the splicing reduction to Tag 0G6R with the fact that pullback keeps short exact sequences with flat third term exact. In particular, `isIso_derivedPullbackComparison_app_boundedAbove` shows that for a complex of flat modules strictly zero above some degree, the canonical comparison from derived pullback to degreewise pullback is invertible. This is the bounded-above computation tagged 06YY; it assumes, as an instance, that the left derived functor of degreewise pullback exists.

The module docstring also announces that this left derived functor always exists, the adjunction `Lf^* ⊣ Rf_*`, the exactness of `Lf^*` and the computation on all K-flat complexes with flat terms; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06YY](https://stacks.math.columbia.edu/tag/06YY) | `isIso_derivedPullbackComparison_app_boundedAbove` | computation on bounded above flat complexes |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackExistence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.DerivedPullbackOnRingedTopoi.derivedAdjunction`, `Stacks.Cohomology.DerivedPullbackOnRingedTopoi.hasLeftDerivedFunctor_pullbackOnHomotopy`, `Stacks.Cohomology.DerivedPullbackOnRingedTopoi.isIso_derivedPullbackComparison_app_kFlat`, `Stacks.Cohomology.DerivedPullbackOnRingedTopoi.isTriangulated_derivedPullback`.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
