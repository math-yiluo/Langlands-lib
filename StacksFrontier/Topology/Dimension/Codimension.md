# Codimension of an irreducible closed subset

Module `StacksFrontier.Topology.Dimension.Codimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an irreducible closed subset Y of a topological space X, `codimension Y` is defined as Mathlib's `Order.coheight Y` in the poset `TopologicalSpace.IrreducibleCloseds X` ordered by inclusion, with values in ℕ∞: the supremum of the lengths e of strict chains Y = Y₀ ⊊ Y₁ ⊊ … ⊊ Yₑ of irreducible closed subsets starting at Y. The theorem `codimension_eq_coheight` states the defining equality, proved by `rfl`.

The module docstring also announces the description of `e ≤ codimension Y` by the existence of a chain of length e starting at Y; the file does not prove it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02I3](https://stacks.math.columbia.edu/tag/02I3) | `codimension` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 14.2.1 | `codimension` | codim of irreducible Z |
| SGA | 1 II 5.9 | `codimension` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Dimension/Codimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `codimension_iff_exists_chain`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
