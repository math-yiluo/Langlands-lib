# Completing a short exact sequence with flat quotient

Module `StacksFrontier.RingTheory.AdicCompletion.ShortExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a short exact sequence 0→K→P→M→0 of modules with M flat, `Stacks.AdicCompletion.SplitShortExact.shortExact_solution` shows that its I-adic completion remains short exact. Flatness gives exactness and injectivity of the first map on each power quotient; compatibility of these injective quotient maps identifies the kernel in the inverse limit.

If M/IM is in addition projective over R/I, `AdicCompletion.map_splitExact_of_projective_quotient_smul_top` supplies a splitting linear over the completed ring. The proof derives projectivity at the higher quotient levels and constructs compatible splittings, then takes their inverse limit. `Stacks.AdicCompletion.SplitShortExact.solution` is the same statement.

The file also carries the module docstrings of a result on completing an extension whose quotient is killed by a power of I (Tag 0BNG); that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05D3](https://stacks.math.columbia.edu/tag/05D3) | `map_splitExact_of_projective_quotient_smul_top` |  |
| [0315](https://stacks.math.columbia.edu/tag/0315) | `AdicCompletion.map_surjective_of_mkQ_comp_surjective` | (1) |
| [0315](https://stacks.math.columbia.edu/tag/0315) | `AdicCompletion.map_surjective` | (2) |
| [0315](https://stacks.math.columbia.edu/tag/0315) | `AdicCompletion.ofTensorProduct_surjective_of_finite` | (4) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 7.3.1 | `map_splitExact_of_projective_quotient_smul_top` | special case |
| EGA | 0 7.3.1 | `AdicCompletion.map_surjective_of_mkQ_comp_surjective` | more general |
| EGA | 0 7.2.12 | `AdicCompletion.ofTensorProduct_surjective_of_finite` | special case |
| EGA | 0 7.3.3 | `AdicCompletion.ofTensorProduct_surjective_of_finite` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/AdicCompletion/ShortExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 33 declarations of the source file 19 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
