# Module length under restriction of scalars

Module `StacksFrontier.RingTheory.Length.Comparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Module.length_le_length_restrictScalars`: let φ : R → S be a map of commutative rings and M an S-module, made an R-module by `Module.compHom M φ`. Then `Module.length S M ≤ Module.length R M`, lengths taken in `ℕ∞`.

A private lemma proves the bound whenever every S-submodule is stable under the R-action: such submodules are R-submodules with the same carriers, so strict chains over S are strict chains over R.

The module docstrings also announce equality for surjective φ, the comparison with the dimension over a residue field and the bound for a localization; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00IX](https://stacks.math.columbia.edu/tag/00IX) | `Module.length_le_length_restrictScalars` | (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Length/Comparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 2 are kept. The 7 left out are not needed by the results for which the extract is made: `LocalizedModule.comapSubmoduleOrderEmbedding`, `LocalizedModule.comapSubmoduleOrderEmbedding_apply`, `Module.length_localizedModule_le`, `length_eq_length_quot`, `length_eq_rank_of_maximal_smul_eq_zero`, `length_lt_top_iff_finite_of_smul_eq_zero`, `length_restrictScalars_eq_of_surjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
