# Support dimension bounds for Ext into a normalized dualizing complex

Module `StacksFrontier.RingTheory.Dualizing.ExtSupportBound`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a Noetherian local ring, `K` a normalized dualizing complex (`IsNormalizedDualizingComplex`), and `M` a finite nonzero `A`-module. The theorem `Dualizing.supportDim_ext_le_neg_degree` (Tag 0A7U) bounds the support dimension of `Ext^i_A(M, K)` by `−i` when `i ≤ 0`, and by `⊥` (the dimension of the zero module) when `i > 0`; the case `i > 0` is the vanishing given by `ext_degree_mem_Icc_of_nontrivial`.

For `i ≤ 0` the proof is by strong induction on the support dimension `d` of `M`. In degree zero, if `d = 0` the support of `Ext^0` lies in that of `M`; otherwise, with `T` the maximal-ideal power torsion of `M` (of finite length) and `Q = M/T` (of positive depth, so `Ext^0(Q, K) = 0`), `Ext^0(M, K)` embeds into the Matlis dual of `T`, whose support is the closed point. In negative degree, `Ext^i(M, K)` is isomorphic to `Ext^i(Q, K)`; a regular element `f` of `Q` in the maximal ideal lowers the support dimension, and `supportDim_ext_quotient_add_one` with the embedding `quotientExtEmbedding` of `Ext^i(Q, K)/f` into `Ext^{i+1}(Q/fQ, K)` gives the bound.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A7U](https://stacks.math.columbia.edu/tag/0A7U) | `supportDim_ext_le_neg_degree` | ext_support_bound |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 2 V 3.1 | `supportDim_ext_le_neg_degree` | (ii) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/ExtSupportBound.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
