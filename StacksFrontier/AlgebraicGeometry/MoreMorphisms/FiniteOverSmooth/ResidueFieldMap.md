# Residue fields and points of a fibre product

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.ResidueFieldMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For scheme morphisms f from X to S and g from Y to S, an isomorphism on residue fields at a point y of Y simplifies both the points and residue fields of the fibre product above y. The file also records how residue-field maps compose in pointed squares.

- `AlgebraicGeometry.pullbackPointOfIsIsoResidueFieldMap` constructs a point over a pair x and y mapping to the same s in S, assuming that the map from κ(s) to κ(y) is an isomorphism. Its two projections are the specified points. `pullback_point_ext_of_isIso_residueFieldMap` proves uniqueness among points with these projections. `isPullbackPointOfIsIsoResidueFieldMap` transports the construction to any cartesian square.
- `isIso_residueFieldMap_pullback_fst_of_right` proves, at a point z projecting to y, that the projection to X induces an isomorphism on residue fields when g does at y. `isIso_residueFieldMap_of_isPullback` gives the same result for an arbitrary pullback square.
- `residueFieldMap_square` proves that the induced residue-field square for a commuting square of schemes commutes when the chosen points are compatible. `algebraMap_residueField_comp_specResidueFieldIso_inv` identifies the residue-field map of the canonical map from Spec κ(x) with the algebra map under the usual affine identification. `isIso_residueFieldMap_of_isPreimmersion` uses surjectivity on stalks to prove that a preimmersion preserves residue fields.

In the classification of pullback points, the tensor product of the residue fields of x and y over κ(s) is then isomorphic to κ(x), whose spectrum has a single point. Pullback symmetry gives the projection statement from the corresponding result for the second projection.

Further lemmas compose and cancel residue-field maps transported along equations of points (`residueFieldCongr_inv_residueFieldMap_comp`, `isIso_residueFieldMap_comp`, `isIso_residueFieldCongr_inv_residueFieldMap_of_comp`).

References: Tags 01JT and 02LE. The comparisons serve the proof of Tag 057K, which carries the residue-field extension of Tag 052E across fibre products.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/ResidueFieldMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
