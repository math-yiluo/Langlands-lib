# Dimension functions in the catenarity criterion

Module `StacksFrontier.Topology.Dimension.DimensionFunctionIsCatenary`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a topological space X, `TopologicalSpace.DimensionFunction.isDimensionFunctionForCatenary` sends a bundled dimension function `δ` to the unbundled predicate `IsDimensionFunctionForCatenary` on its underlying function. Its clauses are supplied respectively by strict decrease on specializations of distinct points and a drop of one on immediate specializations. This is an implication between presentations of the dimension-function conditions, not itself a catenarity theorem.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Dimension/DimensionFunctionIsCatenary.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
