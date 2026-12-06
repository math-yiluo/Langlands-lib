# Geometric irreducibility of fibres under base change

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.FibreBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For scheme morphisms f from X to Y and a from Y′ to Y, the fibre of the base change at y′ is obtained from the fibre of f at a(y′) by extending scalars from κ(a(y′)) to κ(y′).

`AlgebraicGeometry.isPullback_fiberToSpecResidueField_pullbackFst` exhibits the cartesian square over the map from Spec κ(y′) to Spec κ(a(y′)). Given y = a(y′), `geometricallyIrreducible_fiber_pullbackFst_iff` proves that the fibres over y′ and y are geometrically irreducible over their respective residue fields under exactly the same conditions.

The proof uses stability under base change in one direction and descent of geometric irreducibility along the residue-field extension in the other.

References include Tag 054P for the field-extension criterion and Tag 0559 for its application.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/FibreBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
