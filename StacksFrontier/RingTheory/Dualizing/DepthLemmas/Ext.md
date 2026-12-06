# Ext vanishing below ideal depth

Module `StacksFrontier.RingTheory.Dualizing.DepthLemmas.Ext`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a Noetherian ring, `I` an ideal and `M` a finite `R`-module (`R ⧸ I` enters as `Shrink (R ⧸ I)`). Depth is `Module.stacksDepth R I M`, which is `⊤` when `I • M = M`.

- `Module.natCast_le_depth_iff_subsingleton_ext` (Rees): `n ≤ depth_I(M)` if and only if `Extⁱ(R/I, M) = 0` for all `i < n`. When `I • M = M` both sides hold, by `Module.subsingleton_ext_quotient_of_smul_top_eq_top` (Nakayama gives `r ∈ I` acting as the identity on `M`, and `1 - r` kills `R/I`); otherwise it is the regular-sequence criterion.
- `Module.subsingleton_ext_quotient_of_lt_depth`: `Extⁱ(R/I, M) = 0` for `i < depth_I(M)`.
- `ModuleCat.subsingleton_ext_of_lt_ideal_depth`: if `I • M ≠ M`, `N` is finite and `Iᵏ` annihilates `N`, then `Extⁱ(N, M) = 0` for `i < depth_I(M)`, via an `M`-regular sequence in `I` of length `i + 1`.
- `LinearEquiv.smul_top_eq_top_iff`: `I • M = M` is invariant under linear equivalence.

The module docstring also announces `depth_I(M) = inf { i | Extⁱ(R/I, M) ≠ 0 }`, which the file does not prove.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AVZ](https://stacks.math.columbia.edu/tag/0AVZ) | `ModuleCat.subsingleton_ext_of_lt_ideal_depth` | Ext vanishing below depth for modules annihilated by an ideal power |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 2 III 2.8 | `Module.natCast_le_depth_iff_subsingleton_ext` | prof M = inf{i |
| SGA | 2 IV 5.3 | `Module.subsingleton_ext_quotient_of_lt_depth` | Ext^i_A(k, M = k |
| EGA | 0 16.4.4 | `ModuleCat.subsingleton_ext_of_lt_ideal_depth` | Ext^i(k |
| SGA | 2 III 2.2 | `ModuleCat.subsingleton_ext_of_lt_ideal_depth` | Clause (a), special case |
| SGA | 2 III 2.4 | `ModuleCat.subsingleton_ext_of_lt_ideal_depth` | (4)⇒(2) |
| SGA | 2 III 2.8 | `ModuleCat.subsingleton_ext_of_lt_ideal_depth` | Ext^i(k |
| SGA | 2 IV 5.3 | `ModuleCat.subsingleton_ext_of_lt_ideal_depth` | Ext^i_A(k, special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DepthLemmas/Ext.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Module.depth_eq_sInf_nontrivial_ext`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 7 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.
