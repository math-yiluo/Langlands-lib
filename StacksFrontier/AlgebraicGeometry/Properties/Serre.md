# Depth of a local ring along its maximal ideal

Module `StacksFrontier.AlgebraicGeometry.Properties.Serre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme, `IsRegularInCodimension X k` asks that local rings of Krull dimension at most k be regular. For a locally Noetherian scheme, `HasPropertySk X k` asks that each stalk have depth at least the minimum of k and its Krull dimension. `hasPropertySk_iff` unfolds the latter condition. On a local ring `depth_eq_depthSup_of_isLocalRing` identifies depth along the maximal ideal with the supremum of lengths of regular sequences there, since that ideal is proper and the exceptional clause of the depth definition does not apply.

`isNormal_iff_hasPropertySk_two_and_isRegularInCodimension_one` proves Serre's normality criterion for locally Noetherian schemes: normality is equivalent to `(S₂)` and `(R₁)`. Over an affine open the stalks are the prime localizations of the Noetherian section ring. Krull dimension, depth, and regularity transfer across these ring isomorphisms, and the affine Serre criterion identifies the two conditions with normality of the section ring on every affine open. The module docstring also announces the reducedness criterion by `(S₁)` and `(R₀)` and a standalone `(S₀)` result; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [033Q](https://stacks.math.columbia.edu/tag/033Q) | `IsRegularInCodimension` | property_rk |
| [033Q](https://stacks.math.columbia.edu/tag/033Q) | `HasPropertySk` | property_sk |
| [0345](https://stacks.math.columbia.edu/tag/0345) | `isNormal_iff_hasPropertySk_two_and_isRegularInCodimension_one` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 5.8.2 | `IsRegularInCodimension` |  |
| EGA | II 7.3.7 | `isNormal_iff_hasPropertySk_two_and_isRegularInCodimension_one` | partial |
| EGA | IV 5.8.6 | `isNormal_iff_hasPropertySk_two_and_isRegularInCodimension_one` |  |
| EGA | IV 7.3.9 | `isNormal_iff_hasPropertySk_two_and_isRegularInCodimension_one` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/Serre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 12 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
