# Bounding the dimension of a closed subset

Module `StacksFrontier.Topology.Dimension.ClosedSubsetDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Statements

If `Z ⊆ T ⊆ X` and Z is irreducible in X, its preimage in the subspace T is irreducible (`isIrreducible_preimage_subtypeVal`).

For a closed subset S of a quasi-sober space X, `topologicalKrullDim_le_of_forall_closure` shows that `dim S ≤ d` if `dim closure({x}) ≤ d` for each `x ∈ S`, where d is a possibly infinite dimension bound.

## Proof

A chain of irreducible closed subsets of S is also such a chain in X because S is closed. Choose a generic point of its largest member and restrict the whole chain to that point's closure, where the inclusions are still strict. Existence, not uniqueness, of the generic point is used.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Dimension/ClosedSubsetDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
