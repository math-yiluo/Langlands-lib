# Colimits of module sheaves and exact filtered colimits

Module `StacksFrontier.CategoryTheory.Sites.Modules.Colimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a site admitting weak abelian sheafification with the locally bijective maps as sheafification equivalences, `hasSheafify_of_locallyBijective` obtains left-exact abelian sheafification. For a kernel, the comparison on presheaves is locally bijective: sections of the target kernel lift locally through the unit, then their images can be killed after refinement using local injectivity. This supplies preservation of kernels, hence left exactness of the additive sheafification.

Under the same two hypotheses, for a sheaf of rings `R` the instances `instAbelianSheafOfModules` and `instAB5SheafOfModules` make `R`-module sheaves an abelian category with exact filtered colimits (`AB5OfSize.{v, v}`), with the site, ring and module universes independent; exactness of filtered colimits is transferred from presheaves of modules through the sheafification adjunction. `toSheaf_preservesColimits` shows that the forgetful functor to abelian sheaves preserves colimits of diagrams with objects in `Type v` and morphisms in `max u' v`, `u'` the object universe of the site: a sheaf of modules is the sheafification of its underlying presheaf of modules, and sheafifying a presheaf of modules and then forgetting agrees with sheafifying the underlying abelian presheaf. This does not mean that colimits of sheaves are computed sectionwise without sheafification.

The module docstring also announces that the forgetful functor preserves limits, which is not in the file. Existence of limits and colimits is Mathlib's; the table attaches Tag 03DB to the Mathlib declarations for it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03DB](https://stacks.math.columbia.edu/tag/03DB) | `instAB5SheafOfModules` | exactness of filtered colimits |
| [03DB](https://stacks.math.columbia.edu/tag/03DB) | `toSheaf_preservesColimits` | forgetful functor preserves colimits |
| [03DB](https://stacks.math.columbia.edu/tag/03DB) | `SheafOfModules.hasLimitsOfSize` | existence of limits |
| [03DB](https://stacks.math.columbia.edu/tag/03DB) | `SheafOfModules.instHasColimitsOfSizeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf` | existence of colimits |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 II 6.7 | `(anonymous instance)` |  |
| SGA | 4 II 6.7 | `instAB5SheafOfModules` | (AB 5) |
| SGA | 3 I 3.1.1 | `instAB5SheafOfModules` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/Colimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SheafOfModules.toSheaf_preservesLimits`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
