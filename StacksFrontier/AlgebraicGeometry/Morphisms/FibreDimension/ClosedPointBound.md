# Closed-point containment and the dimension of a fiber

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.ClosedPointBound`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For closed subsets `N, L` in a Jacobson space, `Set.subset_of_isClosed_of_closedPoints_subset` says that `N ⊆ L` if L contains every point of N closed in the ambient space. The proof takes the closure of those points, which is N and lies in L.

For a scheme morphism `p : S ⟶ X`, point `x ∈ X`, and subset `Z ⊆ S` containing `p⁻¹{x}`, `AlgebraicGeometry.topologicalKrullDim_fiber_le_of_preimage_subset` transfers a topological Krull dimension bound for Z to the scheme-theoretic fiber `S_x`. The fiber is homeomorphic to the subspace `p⁻¹{x}`, and dimension is monotone under this inclusion into Z. This second assertion needs neither a Jacobson hypothesis nor closedness of x or Z.

The module docstring describes the transfer of a fibre-dimension bound from closed points to all points; the file contains neither of the two results it lists.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/ClosedPointBound.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.fiberDimensionAt_le_of_isClosed_singleton`, `AlgebraicGeometry.fiberDimensionAt_le_of_isClosed_singleton_target`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
