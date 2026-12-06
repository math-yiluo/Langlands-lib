# Open subsets as topological spaces

Module `StacksFrontier.Topology.OpenSubspace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An open subset can be used as an object of the category of topological spaces with its induced topology.

For `X : TopCat` and `U : Opens X`, `Stacks.Topology.openSubspace U` abbreviates `(Opens.toTopCat X).obj U`. This uses Mathlib’s existing functor on open sets, with `TopologicalSpace.Opens.inclusion' U` as the inclusion into X. The open subspace lies in the same `TopCat` universe as X.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/OpenSubspace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
