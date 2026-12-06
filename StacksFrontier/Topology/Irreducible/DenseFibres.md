# Irreducibility from a dense set of fibres

Module `StacksFrontier.Topology.Irreducible.DenseFibres`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An open map over an irreducible subset has irreducible inverse image if the points with irreducible fibres are dense in that subset.

`IsIrreducible.preimage_of_dense_isIrreducible_fiber` gives this for an irreducible subset V of the target Y of an open map f : X → Y, assuming V lies in the closure of the set of points y ∈ V whose fibre f⁻¹{y} is irreducible. The proof applies Mathlib's `IsPreirreducible.preimage_of_dense_isPreirreducible_fiber` and gets nonemptiness from a single point of V with irreducible, hence nonempty, fibre.

For an irreducible space Y, `irreducibleSpace_of_isOpenMap_of_dense_isIrreducible_fiber` applies this to V = Y: if f is open and the points with irreducible fibre are dense in Y, then X is irreducible. Neither result assumes f continuous. The module docstring also announces a version with a continuity hypothesis, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Irreducible/DenseFibres.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `irreducibleSpace_of_continuous_of_dense_isIrreducible_fiber`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
