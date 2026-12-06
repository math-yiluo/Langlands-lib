# Degree bounds for Ext into a normalized dualizing complex

Module `StacksFrontier.RingTheory.Dualizing.ExtDegreeBounds`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a Noetherian local ring, `K` a normalized dualizing complex (`IsNormalizedDualizingComplex`), and `M` a finite nonzero `A`-module of support dimension `d`. The theorem `Dualizing.ext_degree_mem_Icc_of_nontrivial` (Tag 0A7U) shows that `Ext^i_A(M, K)` can be nonzero only when `−d ≤ i ≤ 0`.

Both bounds are proved by strong induction on `d`. For a module of finite length, derived Hom into `K` is the Matlis dual placed in degree zero, so Ext vanishes outside degree zero. Otherwise, if `M` has positive depth, a regular element `f` in the maximal ideal lowers the support dimension, and the long exact Ext sequence for `M/fM` moves the degree by one. If `M` has depth zero, the comparison with the quotient of `M` by its maximal-ideal power torsion (a module of finite length) is surjective, or bijective, in the relevant degree, and the argument passes to that quotient, which has positive depth. Finiteness of the Ext modules enters through Nakayama's lemma for the regular element.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A7U](https://stacks.math.columbia.edu/tag/0A7U) | `ext_degree_mem_Icc_of_nontrivial` | ext_degree_bounds |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 2 V 3.1 | `ext_degree_mem_Icc_of_nontrivial` | (i) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/ExtDegreeBounds.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 16 are kept. The 1 left out are not needed by the results for which the extract is made: `Dualizing.subsingleton_ext_of_isFiniteLength_of_ne_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
