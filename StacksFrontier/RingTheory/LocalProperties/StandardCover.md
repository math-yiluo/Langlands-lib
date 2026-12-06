# Vanishing and finiteness of modules on principal opens

Module `StacksFrontier.RingTheory.LocalProperties.StandardCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f be any family in a commutative semiring R whose range generates the unit ideal. For an R-module M, `Module.subsingleton_of_localizationSpan_range` proves that M is zero if every M localized at fᵢ is zero. The proof applies the elementwise local test for zero after reindexing along the range of f.

`Module.Finite.of_localizationSpan_range` proves finite generation of M if each M localized at fᵢ is finitely generated over R localized at fᵢ. It reindexes the localization-span criterion for finiteness along the same range. These are parts (1) and (2) of Tag 00EO; the other parts announced in the setup comment are not in the file. A closing comment identifies Tag 00EP with Mathlib's `Algebra.FiniteType.of_span_eq_top_target` and `Algebra.FinitePresentation.of_span_eq_top_target`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00EO](https://stacks.math.columbia.edu/tag/00EO) | `Module.subsingleton_of_localizationSpan_range` | (1) |
| [00EO](https://stacks.math.columbia.edu/tag/00EO) | `Module.Finite.of_localizationSpan_range` | (2) |
| [00EP](https://stacks.math.columbia.edu/tag/00EP) | `Algebra.FiniteType.of_span_eq_top_target` | (1) |
| [00EP](https://stacks.math.columbia.edu/tag/00EP) | `Algebra.FinitePresentation.of_span_eq_top_target` | (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Arcata 1.4.2 | `Module.Finite.of_localizationSpan_range` | (ii) fin type, Zariski |
| SGA | 4 IV 8.5.5 | `Algebra.FiniteType.of_span_eq_top_target` | special case |
| SGA | 4 IV 8.5.5 | `Algebra.FinitePresentation.of_span_eq_top_target` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalProperties/StandardCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 2 are kept. The 6 left out are not needed by the results for which the extract is made: `Algebra.FinitePresentation.of_localizationSpan_range`, `Algebra.FiniteType.of_localizationSpan_range`, `IsNoetherianRing.of_localizationSpan_range`, `Module.FinitePresentation.of_localizationSpan_range`, `bijective_of_localized_span_range`, `shortExact_of_localized_span_range`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
