# Krull dimension of a finite chain

Module `StacksFrontier.Topology.Dimension.FiniteSpaces`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `n ∈ ℕ`, `Order.krullDim_fin` computes the order-theoretic Krull dimension of `Fin(n + 1)` with its usual order as n. The identity sequence is a strictly increasing chain with n steps; for the upper bound every strict chain has at most `n + 1` points by cardinality. The module docstring describes a topological space with n + 1 points and Krull dimension n (Tag 0057); the file holds only this order-theoretic computation and constructs no topology.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Dimension/FiniteSpaces.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 1 are kept. The 8 left out are not needed by the results for which the extract is made: `TopologicalSpace.IrreducibleCloseds.coe_iic`, `TopologicalSpace.IrreducibleCloseds.exists_eq_iic`, `TopologicalSpace.IrreducibleCloseds.iic`, `TopologicalSpace.IrreducibleCloseds.iicOrderIso`, `TopologicalSpace.IrreducibleCloseds.iic_strictMono`, `exists_finite_space_of_krullDim`, `isOpen_upperSet_fin_two_iff`, `topologicalKrullDim_eq_krullDim_of_isUpperSet`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
