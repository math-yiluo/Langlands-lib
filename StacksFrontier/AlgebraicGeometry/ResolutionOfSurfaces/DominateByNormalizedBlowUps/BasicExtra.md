# A finite obstruction to lifting a surface modification

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.DominateByNormalizedBlowUps.BasicExtra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_finite_contracted_forall_exists_lift`: let S be a normal integral Noetherian Nagata scheme of dimension at most two and let q : Y → S be proper birational with Y normal integral. The nonclosed points y of Y sent to closed points of S form a finite set. Their stalks are discrete valuation rings and have elements whose residues are transcendental over the base residue field; these elements can be represented as ratios from the base stalks.

For a normal proper birational model l : T → S, a lift g : T → Y with g ≫ q = l exists if at each of these points one can exclude compatible local maps from stalks of T lying over the same base point and having an integral residue-field map over S. The proof forms a common normal modification finite over the fiber product and shows that its projection to T contracts no nonclosed point, hence is an isomorphism; the lift is its inverse followed by the projection to Y. Two auxiliary lemmas are `isFinite_pullback_lift_symm` and `stalkMap_comp_inv_stalkMap_eq`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/DominateByNormalizedBlowUps/BasicExtra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
