# The small étale site of a presheaf

Module `StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleSite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The objects of `SmallEtale` are the representable étale charts (`IsEtaleChart`) into a presheaf on the big fppf site over a scheme. Its morphisms are the maps of charts over the presheaf. Covering families (`SmallEtale.IsCovering`) are those whose underlying scheme maps form a chosen étale covering of the big étale site carried by the fppf site. The associated `SmallEtale.precoverage` generates the small étale topology `SmallEtale.topology`. The statements describing objects and morphisms and covering families are tagged 03ED.

The chart category and its slices are essentially small at the universe u of the schemes (`instEssentiallySmall`, `instEssentiallySmallOver`), using the size bound of the site and full faithfulness of the chart inclusion. From this the low-priority instances `instHasSheafify`, `instHasSheafifyOver`, `instWEqualsLocallyBijective` and `instWEqualsLocallyBijectiveOver` give sheafification, and local equivalences as the locally bijective morphisms, on the site and its slices, for a concrete coefficient category with morphisms and underlying sets in universe u that has limits and colimits and whose forgetful functor preserves limits and u-small filtered colimits and reflects isomorphisms.

The module docstring also mentions a scheme attached to each chart, an essential-smallness instance for the category of schemes of the site, and module-coefficient instances; none of these is declared in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03ED](https://stacks.math.columbia.edu/tag/03ED) | `SmallEtale` | objects and morphisms |
| [03ED](https://stacks.math.columbia.edu/tag/03ED) | `IsCovering` | coverings |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Arcata 2.1.4 | `SmallEtale` | étale X-schemes |
| SGA | 4½ Arcata 2.1.4 | `IsCovering` | étale topology |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleSite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 14 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Space.SmallEtale.instHasSheafifyModuleCat`, `AlgebraicGeometry.Space.SmallEtale.instHasSheafifyOverModuleCat`, `AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijectiveModuleCat`, `AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijectiveOverModuleCat`, `AlgebraicGeometry.Space.SmallEtale.mem_precoverage_iff`, `AlgebraicGeometry.Space.SmallEtale.moduleCatForget_preservesFilteredColimits`, `AlgebraicGeometry.Space.chartScheme`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
