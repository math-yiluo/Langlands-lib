# Closed points in Krull dimension at most one

Module `StacksFrontier.Topology.Dimension.DimensionLEOne`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The results are in `Stacks.Topology.Dimension`, for a T₀ space X with Mathlib's `topologicalKrullDim X` bounded.

- `eq_of_specializes_of_topologicalKrullDim_le_zero`: if dim X ≤ 0, every specialization x ⤳ y is trivial, since the closure of {y} is then maximal among irreducible closed subsets.
- `isClosed_singleton_of_topologicalKrullDim_le_zero`: if dim X ≤ 0, every point is closed.
- `finite_of_topologicalKrullDim_le_zero`: if moreover X is a `NoetherianSpace` and `QuasiSober`, X is finite; each of the finitely many irreducible components is the closure of its generic point, which is closed.
- `isClosed_singleton_of_not_irreducibleComponent_subset`: if dim X ≤ 1 and T is a closed subset containing no irreducible component of X, every point x ∈ T is closed. Otherwise a point y ≠ x of the closure of {x} would give a chain closure {y} ⊊ closure {x} ⊊ C of length 2, with C a component containing x.

The module docstring announces that such a T is finite when X is Noetherian and sober, and a refinement of open covers by disjoint pieces of the components (Tags 0055 and 0052); the file holds neither.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Dimension/DimensionLEOne.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 7 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.Topology.Dimension.exists_disjoint_subordinate_opens_of_topologicalKrullDim_le_one`, `Stacks.Topology.Dimension.finite_of_isClosed_of_ne_univ`, `Stacks.Topology.Dimension.finite_of_not_irreducibleComponent_subset`, `Stacks.Topology.Dimension.isClosed_singleton_of_mem_of_ne_univ`, `Stacks.Topology.Dimension.not_subset_of_ne_univ`, `Stacks.Topology.Dimension.subsingleton_of_isIrreducible_of_ne_univ`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
