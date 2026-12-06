# Finite unions of nowhere dense sets

Module `StacksFrontier.Topology.NowhereDense.FiniteUnion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isNowhereDense_iff_interior_closure_eq_empty` records that Mathlib's `IsNowhereDense A` is by definition `interior (closure A) = ∅`. `isNowhereDense_finite_union` states that for a finset s and sets Aᵢ that are nowhere dense for i ∈ s, the union ⋃_{i ∈ s} Aᵢ is nowhere dense; it is Mathlib's `IsNowhereDense.biUnion`.

The module docstring also announces the empty set, binary unions, unions of finite sets of sets and a bundled statement; the file holds only the two results above.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/NowhereDense/FiniteUnion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `StacksLemmaCompactSubsetSpectral`, `isNowhereDense_empty_union`, `isNowhereDense_sUnion_of_finite`, `isNowhereDense_union`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
