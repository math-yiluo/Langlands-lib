# Geometric inputs to the polar criterion for surface modifications

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Vanishing.PolarGeometricInput`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a two-dimensional Noetherian normal local domain and `f : X ⟶ Spec A` a modification. `finite_setOf_coheight_eq_one_closedFibre` proves finiteness of the vertical codimension-one points by identifying their closures with irreducible components of the closed fiber. `exists_horizontal_through_closure` finds a horizontal codimension-one point specializing to a point on each such closure. It uses the existence of height-one primes avoiding a finite set in a local chart, and the fact that a vertical codimension-one point is not closed in X (`not_isClosed_singleton_of_coheight_eq_one`).

`exists_polar_auxiliary` takes a product of nonzero base elements to construct an auxiliary function vanishing at the vertical points and at chosen horizontal points meeting their closures. `forall_mem_stalkSubring_of_polar_of_isModification` uses this with normality of X to prove regularity of a family of rational functions at all points when it is regular at horizontal codimension-one points and has locally regular differences; the finiteness and auxiliary-function hypotheses of `forall_mem_stalkSubring_of_polar` are discharged for such a modification.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Vanishing/PolarGeometricInput.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
