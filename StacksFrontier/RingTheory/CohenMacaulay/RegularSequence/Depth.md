# A regular sequence realizing the depth of a Cohen–Macaulay local ring

Module `StacksFrontier.RingTheory.CohenMacaulay.RegularSequence.Depth`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a Noetherian Cohen–Macaulay local ring, `exists_isRegular_length_eq_depth_of_cohenMacaulay` finds a regular sequence in the maximal ideal with length equal to depth. The self-module support dimension agrees with ring Krull dimension, so Cohen–Macaulayness and finiteness of the latter rule out infinite depth. A finite supremum of the available integral lengths is attained.

The module docstrings announce further results (a prime-avoidance step for a map of local rings, depth bounds for quotients, finiteness of depth, and the construction of a regular sequence along a map of local rings); they are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 16.5.9 | `exists_isRegular_length_eq_depth_of_cohenMacaulay` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/CohenMacaulay/RegularSequence/Depth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 2 are kept. The 8 left out are not needed by the results for which the extract is made: `depthSup_le_of_supportDim_eq`, `depthSup_ne_top_of_supportDim_eq`, `depth_le_supportDim_self_quot`, `depth_quotSMulTop_succ_le_depth`, `depth_self_ne_top`, `exists_isRegular_length_eq_depth_of_depth_ne_top`, `exists_mem_maximalIdeal_isSMulRegular_map`, `exists_natCast_eq_ringKrullDim`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 6 others belong to declarations left out.
