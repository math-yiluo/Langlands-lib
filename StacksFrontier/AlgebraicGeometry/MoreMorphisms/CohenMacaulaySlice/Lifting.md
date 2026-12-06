# Representing finitely many germs inside a flat affine neighborhood

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.Lifting`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A finite family of germs at a point can be represented by global sections on a single affine open neighborhood contained in any prescribed open containing the point (`Stacks.AlgebraicGeometry.exists_affineOpen_lifts_of_stalk`). Choose a representative of each germ, take a common neighborhood, and shrink using the affine-open basis. The stalk map of the open inclusion identifies these germs with the original ones (`germ_stalkMap_topIso_hom`).

For a morphism locally of finite presentation and flat at the point, the flat locus is open. Taking the representative neighborhood inside it makes its structural morphism flat, by checking all stalk maps (`flat_of_le_flatLocus`); the combination is `exists_affineOpen_lifts_of_isFlatAt`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/Lifting.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
