# Characterization of a dimension function

Module `StacksFrontier.Topology.Dimension.DimensionFunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any topological space X and `δ : X → ℤ`, `TopologicalSpace.exists_dimensionFunction_iff` says that `δ` underlies a bundled dimension function if and only if it strictly decreases along each specialization `x ⤳ y` of distinct points and satisfies `δ(x) = δ(y) + 1` whenever the specialization is immediate. The proof extracts the two defining fields in one direction and packages them together with `δ` in the other. The equivalence requires no separation or Noetherian hypothesis on X. The module docstring also announces a characterization of immediate specializations, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02I9](https://stacks.math.columbia.edu/tag/02I9) | `exists_dimensionFunction_iff` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Dimension/DimensionFunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `TopologicalSpace.isImmediateSpecialization_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
