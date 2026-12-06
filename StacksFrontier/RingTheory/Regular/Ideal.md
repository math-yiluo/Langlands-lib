# Koszul-regular and H₁-regular ideals

Module `StacksFrontier.RingTheory.Regular.Ideal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file defines two predicates on an ideal `I` of a commutative ring `R`, both asking for local generation by a finite family. `Ideal.IsKoszulRegular I` asks that at each prime `p` containing `I` there be some `g ∉ p` and a finite family in `R[1/g]` (`Localization.Away g`) that is Koszul-regular and generates the extension of `I`; `Ideal.IsH1Regular I` asks the same with an H₁-regular family. The element `g` and the family may depend on `p`.

The module docstring also announces regular ideals, the implications among the regularity conditions and the formula `I ∩ J² = I J`; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07CV](https://stacks.math.columbia.edu/tag/07CV) | `IsKoszulRegular` | (2) |
| [07CV](https://stacks.math.columbia.edu/tag/07CV) | `IsH1Regular` | (3) |
| [07CV](https://stacks.math.columbia.edu/tag/07CV) | `Quasiregular.IsQuasiregularIdeal'` | (4) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Regular/Ideal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 2 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 4 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
