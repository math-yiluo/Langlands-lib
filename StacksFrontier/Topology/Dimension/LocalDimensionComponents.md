# Irreducible components of an open subspace

Module `StacksFrontier.Topology.Dimension.LocalDimensionComponents`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Statement

Let `N ⊆ X` be open, and let D be an irreducible component of the subspace N. Then `D̄`, with D viewed in X, is an irreducible component of X (`closure_image_mem_irreducibleComponents_of_isOpen`).

## Proof

The closure is irreducible. If an irreducible set Z contains it, then `Z ∩ N` is nonempty and irreducible, hence equals D by maximality in N. Since `Z ∩ N` is dense in Z, this proves maximality of `D̄`. No Noetherian hypothesis is needed. The module docstring announces that the dimension at a point with a Noetherian open neighbourhood is attained on an irreducible component through the point; that result is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 2.1.6 | `closure_image_mem_irreducibleComponents_of_isOpen` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Dimension/LocalDimensionComponents.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 1 are kept. The 9 left out are not needed by the results for which the extract is made: `eq_of_preimage_subtypeVal_eq`, `exists_isOpen_topologicalKrullDim_inter_le`, `exists_mem_irreducibleComponents_topologicalKrullDimAt_eq`, `exists_mem_irreducibleComponents_topologicalKrullDimAt_eq_of_noetherianSpace`, `image_eq_inter_closure_image_of_mem_irreducibleComponents`, `length_le_topologicalKrullDim_of_forall_subset`, `mem_irreducibleComponent_of_notMem_biUnion`, `topologicalKrullDimAt_closure_image_eq_of_isOpen`, `topologicalKrullDim_le_of_finite_isClosed_cover`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
