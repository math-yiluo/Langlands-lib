# Dimensions and the closed fibre of a flat local map

Module `StacksFrontier.RingTheory.Depth.FlatLocalDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a local homomorphism R → S of commutative local rings, `closedFibreIdeal` is the ideal 𝔪_R S of S, contained in 𝔪_S (`closedFibreIdeal_le_maximalIdeal`). The closed fibre S/𝔪_R S is nonzero and local, with maximal ideal the image of 𝔪_S (`maximalIdeal_quotient_closedFibreIdeal`).

If both rings are Noetherian and S is flat over R, `height_maximalIdeal_eq_add` says that the height of 𝔪_S is the height of 𝔪_R plus the height of the maximal ideal of the closed fibre, by going-down and the height formula. If moreover 𝔪_R S = 𝔪_S, the closed fibre is a field and contributes zero; `ringKrullDim_eq_of_flat_of_map_maximalIdeal_eq` then gives dim R = dim S. The dimension equality uses that extra hypothesis, not just flatness and locality.

The module docstring also announces the dimension formula dim S = dim R + dim(S/𝔪_R S) and the descent of Cohen–Macaulayness from S to R, which are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 6.1.2 | `height_maximalIdeal_eq_add` |  |
| EGA | IV 5.5.1 | `ringKrullDim_eq_of_flat_of_map_maximalIdeal_eq` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Depth/FlatLocalDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 7 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.FlatLocalDimension.coe_eq_ringKrullDim_iff`, `Stacks.FlatLocalDimension.coe_le_ringKrullDim_iff`, `Stacks.FlatLocalDimension.height_maximalIdeal_ne_top`, `Stacks.FlatLocalDimension.isMaximalCohenMacaulay_self_of_flat_local`, `Stacks.FlatLocalDimension.ringKrullDim_eq_add_ringKrullDim_closedFibre_of_flat`, `Stacks.FlatLocalDimension.smul_top_closedFibre_ne_top`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
