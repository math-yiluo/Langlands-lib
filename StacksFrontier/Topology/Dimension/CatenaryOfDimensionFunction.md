# Chain lengths determined by a dimension function

Module `StacksFrontier.Topology.Dimension.CatenaryOfDimensionFunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a space X, `IsDimensionFunctionForCatenary` requires δ : X → ℤ to decrease strictly under any strict specialization and by one under an immediate specialization. Assume X is sober. For x specializing to y, `chain_length_le_delta_diff` bounds a chain of irreducible closed subsets between the closures of y and x by δ(x) − δ(y). Sobriety supplies generic points for the chain terms. If the chain is maximal in the sense that no intermediate term can be inserted, its generic points specialize immediately, so the length telescopes to the difference (`maximal_chain_length_eq`).

A longest chain exists because possible lengths form a nonempty bounded subset of ℕ, and it is maximal by the insertion criterion. Therefore `codim_closure_singleton_eq_delta_diff` computes the topological codimension as δ(x) − δ(y), viewed in the extended naturals. Length counts strict inclusions, not vertices. The module docstring announces that a sober space with a dimension function is catenary; that theorem is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 X 1.6 | `IsDimensionFunctionForCatenary` |  |
| EGA | 0 14.1.1 | `IsClosedIrreducibleChain` |  |
| EGA | 0 2.1.2 | `isIrreducible_closure_singleton` |  |
| EGA | 0 2.1.2 | `specializes_iff_closure_singleton_subset` |  |
| SGA | 4 IV 4.2.2 | `specializes_iff_closure_singleton_subset` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Dimension/CatenaryOfDimensionFunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 41 declarations of the source file 36 are kept. The 5 left out are not needed by the results for which the extract is made: `isCatenarySpace_and_topCodim_eq_of_isDimensionFunction`, `isCatenary_of_isSober_of_dim`, `isGenericPoint_closure_singleton_self`, `isMaximalFinChain_coe`, `specializes_of_closure_singleton_subset`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
