# The flat parameter open and a criterion for general smoothness

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniFlatOpenFamily`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the universal divisor family over the affine parameter space, `universalFamilyMapOver` restricts the source over a parameter open W. If the original scheme is smooth, locally of finite type and quasi-compact over the field, `exists_nonempty_opens_flat_universalFamilyMapOver` uses generic flatness over the irreducible parameter space to find a nonempty flat open. On a flat open, `mem_smoothLocus_of_isPullback_of_mem_smoothLocus` lifts smoothness at a point in a specialized fibre to smoothness of the family there, assuming local finite presentation of the fibre morphism.

Write `r = dim V`, and let `nonSmoothToXOver` be the map from the nonsmooth locus over W to X. When X is smooth and locally of finite type, the underlying space of the universal divisor is Noetherian, `W ≠ ∅` and `r ≥ 1`, `exists_nonempty_opens_subset_smoothLocus_of_closedPoints_over` gives a nonempty open `U` of the parameter space whose preimage under the universal family `q` lies in the smooth locus of `q`, provided the dimension of the fibre of `nonSmoothToXOver W` over `x` plus the local dimension of X at `x` is at most `r − 1` at every closed `x ∈ X`. The proof applies the dimension count `exists_nonempty_opens_preimage_subset_smoothLocus_of_closedPoints` to the restriction over W, using that closed points of the nonsmooth locus map to closed points of X, and intersects the resulting open with W. For closed x, `topologicalKrullDim_fiber_nonSmoothToXOver_le_of_closedPoints` uses the Jacobson property to bound the fibre dimension by that of a closed subset containing those nonsmooth closed points. The dimension bounds are inputs to the criterion.

The module docstring also lists a version of the criterion from a fibre bound over W alone; the file does not contain it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniFlatOpenFamily.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 20 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Bertini.FamilyDivisors.exists_nonempty_opens_subset_smoothLocus_of_fiber_le_over`, `Stacks.Bertini.FamilyDivisors.fiber_nonSmoothToXOver_le_of_isClosed_singleton`, `Stacks.Bertini.FamilyDivisors.jacobsonSpace_nonSmoothSubschemeOver`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
