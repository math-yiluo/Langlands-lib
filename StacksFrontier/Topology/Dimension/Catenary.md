# Catenarity through chains of irreducible closed subsets

Module `StacksFrontier.Topology.Dimension.Catenary`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For irreducible closed subsets `Y ⊆ Y′` of a topological space, `IrreducibleClosedsCodim.topCodim Y Y′` is the supremum in `ℕ∞` of the lengths of strict chains (`LTSeries` in `IrreducibleCloseds X`) from Y to Y′; length counts inclusions, not terms. The predicate `IrreducibleClosedsCodim.IsMaximalChain` requires each consecutive pair of the chain to be a cover in the poset. A space is `IrreducibleClosedsCodim.IsCatenarySpace` when for all `Y ⊆ Y′` the supremum is finite and every maximal chain from Y to Y′ has that length.

`TopologicalSpace.IsIrreducibleChain` and `TopologicalSpace.IsIrreducibleChain.IsMaximal` encode chains instead as lists of sets, strictly increasing under `⊂`, with prescribed first and last members, maximal when no irreducible closed set lies strictly between consecutive members. By `IrreducibleClosedsCodim.isCatenarySpace_iff_isIrreducibleChain`, the space is catenary exactly when for each pair `T ⊆ T′` of irreducible closed sets there is an `n` such that all list chains from T to T′ have at most `n + 1` members and maximal ones have exactly `n + 1`. The proof passes between lists and series via `IrreducibleClosedsCodim.ofIrreducibleChain` and `IrreducibleClosedsCodim.toSetChain`; inserting an intermediate irreducible closed subset contradicts maximal length. `IrreducibleClosedsCodim.topCodim_eq_of_le_iff` preserves codimension under an order embedding that is surjective onto the irreducible closed subsets below the image of the upper endpoint.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02I1](https://stacks.math.columbia.edu/tag/02I1) | `IsCatenarySpace` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 14.1.1 | `IsIrreducibleChain` |  |
| EGA | 0 14.2.1 | `topCodim` | special case |
| EGA | 0 14.3.1 | `IsMaximalChain` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Dimension/Catenary.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
