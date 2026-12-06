# Unbounded derived adjunction for ringed topoi

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPushforward.AdjunctionForRingedTopoi`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : RingedToposSiteHom X Y` of ringed topoi (all three universes equal to `w`), `homotopyPullbackPushforwardAdjunction` gives the adjunction on homotopy categories. `exists_quasiIso_isKInjective` supplies a quasi-isomorphism into a K-injective complex; the pushforward consequently has an unbounded right derived functor `derivedPushforward`, with `derivedPushforwardUnit` invertible on K-injectives. `hasResolutions_isKFlat` (Tag 06YS) shows that the class `IsKFlat` of K-flat complexes with flat terms resolves every complex (`HasResolutions`).

For a class `P` with `HasResolutions P` and `PullbackInvertsQuasiIso f P` (degreewise pullback followed by localization inverts quasi-isomorphisms between members of `P`), `pullbackOnHomotopy_hasLeftDerivedFunctor` gives existence of the left derived functor. `derivedPullback` (Lf^*) names the left derived functor, assumed to exist as an instance argument, and `derivedPullbackComparison` is its natural comparison to localized degreewise pullback.

`derivedPullbackPushforwardAdjunctionOfAbsolute` gives `Lf^* ⊣ Rf_*` once the pullback derivation remains a left derivation after composing with the derived pushforward. The corresponding right-derivation condition on pushforward follows from its K-injective computation. `derivedPullbackPushforwardAdjunction` supplies the remaining composition condition by using resolutions in `P` and the inversion hypothesis, and `derivedPullbackPushforwardAdjunction_unit_fac` compares its unit with the original homotopy adjunction unit. `derivedPullbackPushforwardAdjunctionOfKFlat` takes `P = IsKFlat`, a hypothesis `hmos` that `f.u` is a morphism of sites, and the inversion property for `IsKFlat` (stated as implied by `hmos`) as input. When `f.pullbackTopos` preserves finite limits and finite colimits, all quasi-isomorphisms are preserved (`pullbackInvertsQuasiIso_top`), so `derivedPullbackPushforwardAdjunctionOfExact` uses the class of all complexes instead, and `pullbackOnHomotopy_hasLeftDerivedFunctor_of_exact` gives existence of Lf^*.

The module docstring also lists compatibility statements for the counits, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06YY](https://stacks.math.columbia.edu/tag/06YY) | `derivedPullback` | the derived pullback functor |
| [06YY](https://stacks.math.columbia.edu/tag/06YY) | `derivedPullbackComparison` | canonical comparison |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/AdjunctionForRingedTopoi.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 33 declarations of the source file 28 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullbackPushforwardAdjunctionOfAbsolute_counit_fac`, `Stacks.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullbackPushforwardAdjunctionOfKFlat_counit_fac`, `Stacks.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullbackPushforwardAdjunctionOfKFlat_unit_fac`, `Stacks.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullbackPushforwardAdjunction_counit_fac`, `Stacks.Cohomology.DerivedPullbackPushforwardAdjunction.pullbackOnHomotopy_hasLeftDerivedFunctor_of_kFlat`.
- 6 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
