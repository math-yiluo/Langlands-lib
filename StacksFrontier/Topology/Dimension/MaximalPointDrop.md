# Preirreducibility after intersection with an open set

Module `StacksFrontier.Topology.Dimension.MaximalPointDrop`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For subsets `C, V` of a topological space, `IsPreirreducible.inter_of_isOpen` proves that `C ∩ V` is preirreducible if C is preirreducible and V is open. For two opens meeting `C ∩ V`, intersect each with V and apply preirreducibility of C to the two resulting opens. Preirreducibility does not assert nonemptiness, so no nonemptiness hypothesis on `C ∩ V` is needed.

The module docstring announces that the local dimension of a closed subset drops at a point maximal in it but not in the ambient space; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Dimension/MaximalPointDrop.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `exists_isOpen_inter_subset_closure_singleton`, `exists_le_topologicalKrullDimAt_of_specializes`, `exists_specializes_forall_specializes_imp_eq`, `ne_sUnion_irreducibleComponents_of_ne_univ`, `succ_le_topologicalKrullDim_of_not_subset`, `topologicalKrullDimAt_subtype_eq_of_isMax`, `topologicalKrullDim_inter_le_pred_of_not_subset`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
