# Restriction to a slice preserves flatness

Module `StacksFrontier.CategoryTheory.Sites.Modules.Gate18b.FlatRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isFlat_over`: for a ringed site `X` at a single universe `u` (`RingedSite.{u, u, u}`), with weak sheafification and `WEqualsLocallyBijective` for abelian groups on `X.J` and on `X.J.over U`, the restriction `F.over U` of a flat sheaf of `X.O`-modules `F` to the slice over an object `U` is flat over `X.O.over U`. Extension by zero preserves and reflects exactness of short complexes, and compares tensoring on the slice by the restriction with tensoring on the site by the original sheaf. After converting between the left and right tensor conventions, these facts transport preservation of exactness to the slice. Tensoring there already preserves finite colimits, and applying the reflected exactness test also to short complexes with zero first map gives preservation of monomorphisms. Together these give the required exactness.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0E8J](https://stacks.math.columbia.edu/tag/0E8J) | `isFlat_over` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 V 1.6.1 | `isFlat_over` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/Gate18b/FlatRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.FlatRestriction.exactFunctor_of_reflecting_extension_exported`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
