# Nagata schemes and universal Japaneseness

Module `StacksFrontier.AlgebraicGeometry.Properties.Nagata`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsUniversallyJapaneseScheme` asks that each point have an affine open neighbourhood with a universally Japanese ring of sections. The theorem `isNagataScheme_iff_isLocallyNoetherian_and_isUniversallyJapaneseScheme` identifies the Nagata condition with local Noetherianity together with this property. On rings the Nagata condition is equivalent to being Noetherian and universally Japanese. A Nagata affine cover gives local Noetherianity and the required neighbourhoods; conversely, local Noetherianity supplies the Noetherian condition on each of the universally Japanese affine neighbourhoods.

The module docstring also announces criteria for an integral scheme to be Japanese, their passage to open subschemes, and a criterion through integral closed subschemes; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [033S](https://stacks.math.columbia.edu/tag/033S) | `IsUniversallyJapaneseScheme` | universally_japanese_scheme |
| [033Z](https://stacks.math.columbia.edu/tag/033Z) | `isNagataScheme_iff_isLocallyNoetherian_and_isUniversallyJapaneseScheme` |  |
| [033U](https://stacks.math.columbia.edu/tag/033U) | `isNagataScheme_iff_isLocallyNoetherian_and_isUniversallyJapaneseScheme` | the forward implication: a Nagata scheme is locally Noetherian |
| [033S](https://stacks.math.columbia.edu/tag/033S) | `IsJapaneseScheme` | japanese_scheme |
| [033S](https://stacks.math.columbia.edu/tag/033S) | `IsNagataScheme` | nagata_scheme |
| [033Y](https://stacks.math.columbia.edu/tag/033Y) | `nagata_iff_integral_closed_subschemes_japanese` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 5.11.4 | `IsUniversallyJapaneseScheme` |  |
| SGA | 4 IX 2.14.2 | `IsUniversallyJapaneseScheme` |  |
| EGA | IV 7.7.2 | `isNagataRing_iff_isUniversallyJapaneseRing_and_isNoetherianRing` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/Nagata.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `isJapaneseScheme_open`, `isJapaneseScheme_open_aux`, `isJapaneseScheme_tfae`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
