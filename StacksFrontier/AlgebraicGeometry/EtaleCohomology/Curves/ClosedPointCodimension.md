# Coheight of a point and dimension of a scheme

Module `StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.ClosedPointCodimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any scheme X and x ∈ X, `coheight_le_topologicalKrullDim` bounds the order-theoretic coheight of x by the topological Krull dimension of X. The order equivalence from points to irreducible closed subsets identifies the relevant Krull dimensions, after which the general coheight bound applies. No one-dimensionality, Noetherianity, or closed-point hypothesis is needed.

The results on curves, including codimension one of their non-generic points, that the module docstring announces are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EtaleCohomology/Curves/ClosedPointCodimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.IsCurve.coheight_eq_one`, `AlgebraicGeometry.IsCurve.krullDimLE_stalk`, `AlgebraicGeometry.IsCurve.ordHom`, `AlgebraicGeometry.IsCurve.ordHom_of_isUnit`, `AlgebraicGeometry.lt_genericPoint`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
