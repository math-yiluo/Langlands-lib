# Subspaces of locally Noetherian spaces

Module `StacksFrontier.Topology.Dimension.DimensionFunctionObstruction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`TopologicalSpace.IsLocallyNoetherianSpace.subtype` proves that every subset S of a locally Noetherian topological space X (in the sense of `TopologicalSpace.IsLocallyNoetherianSpace`: each point has a Noetherian open neighbourhood) is locally Noetherian in the subspace topology. S need not be open. For x ∈ S and a Noetherian open neighbourhood U of x in X, the trace S ∩ U is an open neighbourhood of x in S, and it embeds inducingly into U, so it is Noetherian.

The Čech obstruction to gluing dimension functions mentioned in the module docstring is not part of this theorem.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Dimension/DimensionFunctionObstruction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 37 declarations of the source file 1 are kept. The 36 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
