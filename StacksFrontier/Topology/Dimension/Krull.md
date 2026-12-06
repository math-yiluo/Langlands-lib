# Krull dimension of a space and at a point

Module `StacksFrontier.Topology.Dimension.Krull`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Dimension and its minimum

`topologicalKrullDim_eq_bot_iff_isEmpty` says the dimension is bottom exactly for the empty space: otherwise the closure of a point gives an irreducible closed subset. A nonempty discrete space has dimension zero (`topologicalKrullDim_eq_zero_of_discreteTopology_nonempty`), since its irreducible closed subsets are singletons.

`stacksTopologicalKrullDimAt` is the infimum of the dimensions of open neighbourhoods of a point. It is attained by well-foundedness of the extended dimension order (`topologicalKrullDimAt_isLeast`). It is nonnegative (`topologicalKrullDimAt_nonneg`) and bounded by the ambient dimension (`topologicalKrullDimAt_le_topologicalKrullDim`), using nonemptiness of the neighbourhoods and the whole space as one choice.

## Comparison of spaces

An embedding cannot increase the dimension at the source point beyond that at its image (`topologicalKrullDimAt_le_of_isEmbedding`): pull back a neighbourhood and compare its dimension to that of the original. For an open embedding the images of source neighbourhoods give the other inequality (`Topology.IsOpenEmbedding.topologicalKrullDimAt_eq`), yielding homeomorphism invariance (`topologicalKrullDimAt_eq_of_homeomorph`). For subspaces of one space, inclusion gives monotonicity of their ordinary dimensions (`topologicalKrullDim_le_of_subset`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0055](https://stacks.math.columbia.edu/tag/0055) | `topologicalKrullDim_eq_bot_iff_isEmpty` | (3) |
| [0055](https://stacks.math.columbia.edu/tag/0055) | `stacksTopologicalKrullDimAt` | (4) |
| [0055](https://stacks.math.columbia.edu/tag/0055) | `topologicalKrullDimAt_isLeast` | (4) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 14.1.2 | `stacksTopologicalKrullDimAt` | dim_x formula |
| SGA | 3 VIB 1.5 | `stacksTopologicalKrullDimAt` |  |
| SGA | 7 XV 1.2 | `stacksTopologicalKrullDimAt` |  |
| EGA | 0 14.1.2 | `topologicalKrullDimAt_isLeast` | dim_x(X)=inf_U dim(U) |
| SGA | 3 VIB 1.5 | `topologicalKrullDimAt_isLeast` | partial |
| EGA | 0 14.1.12 | `topologicalKrullDim_eq_zero_of_discreteTopology_nonempty` | dim(X) = 0 |
| EGA | 0 14.1.4 | `topologicalKrullDim_le_of_subset` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Dimension/Krull.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 12 are kept. The 2 left out are not needed by the results for which the extract is made: `topologicalKrullDimAt_ne_bot`, `topologicalKrullDim_preimage_val`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `topologicalKrullDimAt` is `stacksTopologicalKrullDimAt` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 7 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
