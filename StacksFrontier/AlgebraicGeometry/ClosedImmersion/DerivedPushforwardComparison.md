# Exact direct image along a closed immersion and derived comparison

Module `StacksFrontier.AlgebraicGeometry.ClosedImmersion.DerivedPushforwardComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism i : Z ⟶ X of ringed spaces, both universe levels equal, direct image of sheaves of modules is additive (`additive_modulePushforward`) and preserves finite limits, being a right adjoint (`preservesFiniteLimits_modulePushforward`). When the underlying map of i is a closed embedding, `preservesEpimorphisms_modulePushforward` proves that it preserves epimorphisms. An epimorphism of sheaves of modules is a morphism that is surjective on all stalks. At a point of the image of i, the stalk of a direct image is identified with the stalk upstairs because a closed embedding is inducing, and `stalkPushforward_naturality`, the naturality of this comparison in the presheaf, transports surjectivity. Off the image, the stalk of the direct image of the target is zero. With left exactness this gives `preservesFiniteColimits_modulePushforward`, so direct image along such a morphism is exact. Instances give the same for a closed immersion of schemes: preservation of epimorphisms and of finite colimits by the direct image along its underlying morphism of ringed spaces, and by `Scheme.Modules.pushforward` (`preservesFiniteColimits_pushforward`).

For any additive functor F between abelian categories with derived categories that preserves finite limits and finite colimits, the functor F induces on unbounded derived categories is a lift of the termwise functor on homotopy categories followed by localization. It is therefore a right derived functor of that composite (`isRightDerivedFunctor_mapDerivedCategory`), the composite has a total right derived functor (`hasRightDerivedFunctor_mapHomotopyCategory_comp_Qh`), and uniqueness of right derived functors gives the isomorphism `mapDerivedCategoryIsoTotalRightDerived` between the two. The exactness result does not describe full faithfulness or the essential image. The module docstring also announces the compatibility of this isomorphism with the maps out of the homotopy category, its existential form, its case for a closed immersion of schemes, and exactness for a morphism whose base map is a homeomorphism; none of these is in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08KS](https://stacks.math.columbia.edu/tag/08KS) | `preservesFiniteLimits_modulePushforward` | exactness only; full faithfulness and the essential image are not covered |
| [08KS](https://stacks.math.columbia.edu/tag/08KS) | `preservesFiniteColimits_modulePushforward` | exactness only; full faithfulness and the essential image are not covered |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedImmersion/DerivedPushforwardComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 11 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.ClosedImmersion.exists_closedImmersionDerivedPushforwardComparison`, `Stacks.ClosedImmersion.exists_mapDerivedCategoryIsoTotalRightDerived`, `Stacks.ClosedImmersion.mapDerivedCategoryIsoTotalRightDerived_fac_app`, `Stacks.ClosedImmersion.mapDerivedCategoryIsoTotalRightDerived_fac_app_assoc`, `Stacks.ClosedImmersion.preservesFiniteColimits_modulePushforward_of_isIso_base`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
