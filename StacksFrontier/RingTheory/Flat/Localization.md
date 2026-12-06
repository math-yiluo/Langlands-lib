# Flatness and localization

Module `StacksFrontier.RingTheory.Flat.Localization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a localization `Rs` of a commutative ring `R` at a submonoid `S` and an `Rs`-module `M` with compatible `R`-action, `flat_iff_flat_localization` equates flatness of `M` over `R` with flatness over `Rs`; it is Mathlib's `Module.flat_iff_of_isLocalization`.

For an arbitrary `R`-module `M`, `flat_iff_forall_flat_atPrime` characterizes `R`-flatness by flatness of each `Mₚ` over `Rₚ` for all prime ideals p, and `flat_iff_flat_localizedModule_atMaximal` does the same for all maximal ideals. In both, flatness of `M` gives flatness of every localization, and conversely flatness of `Mₚ` over `Rₚ` gives its flatness over `R`, so that Mathlib's maximal-ideal test `Module.flat_of_localized_maximal` applies.

The module docstring also announces flatness of a localization over `R` and two tests for modules over an `R`-algebra by localizing at primes or maximal ideals of the algebra; the file does not hold them.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00HT](https://stacks.math.columbia.edu/tag/00HT) | `flat_iff_flat_localization` | part2 |
| [00HT](https://stacks.math.columbia.edu/tag/00HT) | `flat_iff_forall_flat_atPrime` | part3 |
| [00HT](https://stacks.math.columbia.edu/tag/00HT) | `flat_iff_flat_localizedModule_atMaximal` | part4 |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 IV 1.2 | `flat_iff_flat_localization` | (i) 2nd assertion |
| SGA | 1 IV 1.2 | `flat_iff_forall_flat_atPrime` | B = A, primes |
| SGA | 1 IV 1.2 | `flat_iff_flat_localizedModule_atMaximal` | B = A |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/Localization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 4 are kept. The 5 left out are not needed by the results for which the extract is made: `flat_R_of_flat_local`, `flat_of_flat_atPrime`, `flat_of_flat_localizedModule_maximal`, `flat_of_isLocalization`, `part6_scalarTower`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 3 others belong to declarations left out.
