# Generators of module sheaves from slice sites

Module `StacksFrontier.CategoryTheory.Sites.Modules.ExtensionByZeroGenerators`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a small site, the extensions by zero of the structure modules on slices generate sheaves of modules. Each such extension also gives a sheafified free module on a representable.

For a sheaf of rings `O`, `extensionByZeroGen` is the section over `U` of the extension by zero of `O.over U` obtained from the image of 1 under the adjunction unit. The map `fromExtensionByZero` sends that section to a prescribed section of a module sheaf `M`. The bijection `fromExtensionByZeroEquiv` identifies sections of `M` over `U` with maps from the extension. It uses the slice adjunction and the fact that evaluation at the terminal slice object identifies global sections on the slice with sections over `U`.

`exists_epi_from_coproduct_extensionByZero` states that some direct sum of these extensions maps epimorphically onto `M`. Its witness is `fromGenerators`, the map from the direct sum indexed by all pairs of a site object and a section there. Each section is hit by the generator of its own summand, giving surjectivity on the underlying presheaves. The comparison `extensionByZeroIsoSheafifiedFreeYoneda` identifies the extension with the sheafification of the free presheaf of modules on the representable of `U`. Both corepresent evaluation at `U`, and the comparison matches the generating sections.

The generation theorem gives the sheaf statement in Tag 03EW, part (3). The constructions use a single universe for the small site, rings, and modules and assume weak abelian sheafification with `J.WEqualsLocallyBijective`.

Related references are Tag 03EV and Tag 03ET, as well as SGA 4 II 6.8, SGA 3 I 3.1.2.1, and SGA 4 IV 11.3.3.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03EW](https://stacks.math.columbia.edu/tag/03EW) | `exists_epi_from_coproduct_extensionByZero` | part (3) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 II 6.8 | `sheafifiedFreeYoneda` |  |
| SGA | 3 I 3.1.2.1 | `sheafifiedFreeYonedaEquiv` | more general |
| SGA | 4 IV 11.3.3 | `isIso_freeYonedaToExtensionByZero` | special case |
| SGA | 4 IV 11.3.3 | `extensionByZeroIsoSheafifiedFreeYoneda` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/ExtensionByZeroGenerators.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 24 are kept. The 1 left out are not needed by the results for which the extract is made: `SheafOfModules.fromExtensionByZeroEquiv_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
