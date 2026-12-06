# Nakayama’s lemma for a nilpotent ideal

Module `StacksCore.RingTheory.Nakayama`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `I` be a nilpotent ideal of a commutative ring `R`.

- `Submodule.eq_bot_of_le_smul_of_isNilpotent`: if `N ≤ IN` for a submodule `N`, then `N = 0`. Iterating the inequality gives `N ≤ IⁿN`, which is zero for some `n`.
- `Submodule.le_of_le_smul_of_isNilpotent`: if `N' ≤ N + IN'`, then `N' ≤ N`. Apply the preceding result to the image of `N'` in `M/N`.
- `LinearMap.surjective_of_surjective_comp_mkQ_of_isNilpotent`: if the composite of `φ : N →ₗ[R] M` with `M → M/IM` is surjective, then `φ` is surjective. The hypothesis gives `M = im φ + IM`, so the preceding result gives `im φ = M`.

No finite-generation hypothesis is needed. The module docstring also describes parts (5), (7) and (12) of Tag 00DV (surjectivity after localizing, and generating sets); they are not in this file. The last row of the table attaches part (6) to Mathlib's `LinearMap.surjective_of_surjective_comp_mkQ`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00DV](https://stacks.math.columbia.edu/tag/00DV) | `Submodule.eq_bot_of_le_smul_of_isNilpotent` | (9) |
| [00DV](https://stacks.math.columbia.edu/tag/00DV) | `Submodule.le_of_le_smul_of_isNilpotent` | (10) |
| [00DV](https://stacks.math.columbia.edu/tag/00DV) | `LinearMap.surjective_of_surjective_comp_mkQ_of_isNilpotent` | (11) |
| [00DV](https://stacks.math.columbia.edu/tag/00DV) | `LinearMap.surjective_of_surjective_comp_mkQ` | (6): `N → M` with `N/IN → M/IM` surjective, `M` finite and `I ⊆ rad(R)` forces `N → M` surjective. Mathlib swaps the names of source and target. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/RingTheory/Nakayama.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 4 are kept. The 6 left out are not needed by the results for which the extract is made: `LinearMap.exists_sub_one_mem_and_localizedMap_surjective_of_surjective_comp_mkQ`, `LinearMap.exists_sub_one_mem_and_map_surjective_of_surjective_comp_mkQ`, `Submodule.exists_sub_one_mem_and_span_image_eq_top`, `Submodule.exists_sub_one_mem_and_span_image_mkLinearMap_eq_top`, `Submodule.span_eq_top_of_span_image_mkQ_eq_top_of_isNilpotent`, `span_sup_smul_top_eq_top_of_span_image_mk_eq_top`.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
