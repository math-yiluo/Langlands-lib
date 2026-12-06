# Slicing by an element avoiding the minimal primes

Module `StacksFrontier.RingTheory.CohenMacaulay.SliceDimensionDrop`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Noetherian local ring R and an element x of the maximal ideal lying in no minimal prime, `ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_notMem_minimalPrimes` gives dim(R/xR) + 1 = dim(R), from the corresponding support-dimension statement for R as a module over itself.

If moreover R is Cohen–Macaulay (`Module.IsMaximalCohenMacaulay R R`), the numerical criterion `Module.IsMaximalCohenMacaulay.isRegular_iff_ringKrullDim_add_length_eq_ringKrullDim` turns this identity into the following.

- `Module.IsMaximalCohenMacaulay.isRegular_singleton_of_notMem_minimalPrimes`: `[x]` is an R-regular sequence.
- `Module.IsMaximalCohenMacaulay.isSMulRegular_of_notMem_minimalPrimes`: x is a nonzerodivisor on R.
- `Module.IsMaximalCohenMacaulay.quotient_span_singleton_of_notMem_minimalPrimes`: R/xR is, for some local ring structure, a Cohen–Macaulay local ring with dim(R/xR) + 1 = dim(R).

The element x is given; the module docstring also announces prime avoidance and the choice of such an element from a prescribed ideal, which are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 16.2.3.1 | `ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_notMem_minimalPrimes` | clause (ii), M = A |
| EGA | 0 16.3.7 | `ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_notMem_minimalPrimes` | Local ring, special case |
| EGA | 0 16.5.5 | `Module.IsMaximalCohenMacaulay.quotient_span_singleton_of_notMem_minimalPrimes` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/CohenMacaulay/SliceDimensionDrop.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 4 are kept. The 5 left out are not needed by the results for which the extract is made: `Ideal.exists_mem_forall_notMem_of_finite`, `IsCohenMacaulayLocalRing.exists_mem_maximalIdeal_isSMulRegular_map_of_ringKrullDim_lt`, `Module.IsMaximalCohenMacaulay.exists_mem_isSMulRegular_map_quotient_isMaximalCohenMacaulay`, `Module.IsMaximalCohenMacaulay.exists_mem_notMem_minimalPrimes_of_ringKrullDim_quotient_lt`, `lt_add_one_of_ne_bot_of_ne_top`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 3 others belong to declarations left out.
