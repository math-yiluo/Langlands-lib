# Open embeddings and generic points of irreducible components

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Birational.RestrictOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An open embedding of topological spaces preserves and reflects generic points of irreducible components. No sobriety or finiteness is required.

- `Topology.IsOpenEmbedding.mem_genericPoints`: if i : X → Y is an open embedding and x is generic in an irreducible component of X, then i(x) is generic in one of Y. A component of Y containing i(x) pulls back to a component of X containing the closure of x. Maximality makes these equal; the closure of the image recovers the component of Y.
- `Topology.IsOpenEmbedding.mem_genericPoints_of_image`: conversely, if i(x) is generic in a component of Y, the preimage of that component is a component of X and equals the closure of x.

The module docstring also discusses birationality of normalization after restriction to an open; this file proves only the two topological implications.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0C1R](https://stacks.math.columbia.edu/tag/0C1R) | `AlgebraicGeometry.Scheme.isFinite_normalization` | finite_normalization |
| [0C1R](https://stacks.math.columbia.edu/tag/0C1R) | `AlgebraicGeometry.Scheme.surjective_normalization` | finite_normalization |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Birational/RestrictOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.isBirational_normalization_morphismRestrict`, `Topology.IsOpenEmbedding.mem_genericPoints_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
