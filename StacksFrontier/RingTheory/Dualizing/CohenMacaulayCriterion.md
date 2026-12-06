# Cohen–Macaulay modules detected by a normalized dualizing complex

Module `StacksFrontier.RingTheory.Dualizing.CohenMacaulayCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a Noetherian local ring, `K` a normalized dualizing complex in `D(A)` (modules in universe `max v u`), and `M` a nonzero finite `A`-module. `isCohenMacaulay_iff_ext_concentrated` proves that the following are equivalent: `M` is Cohen–Macaulay; `Ext^i_A(M, K)` is nonzero for at most one integer `i`; `Ext^{−i}_A(M, K)` vanishes for every `i` other than `dim Supp M` (read as a nonnegative integer).

Cohen–Macaulay implies concentration by the degree bounds on Ext: depth is the least `i` with `Ext^{−i}` nonzero and every nonzero degree lies in `[−dim Supp M, 0]`. The third condition implies the second directly. For the converse, if Ext is nonzero only in degree `−d`, the derived dual `RHom(M, K)` is a finite module `E` placed in degree `−d`; biduality recovers `M` as `Ext^{−d}(E, K)`, so the support bound gives `dim Supp M ≤ d = depth M`, while `depth M ≤ dim Supp M` always holds.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B5A](https://stacks.math.columbia.edu/tag/0B5A) | `isCohenMacaulay_iff_ext_concentrated` | cm_criterion |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/CohenMacaulayCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
