# Essential finite type of residue fields

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.FunctionFieldEssFiniteType`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a locally finite-type morphism to Spec R, sections of an affine open of the source form a finite-type R-algebra (`AlgebraicGeometry.finiteType_appLE_top`). The structure maps to the source stalk and its residue field give compatible scalar towers (`AlgebraicGeometry.isScalarTower_sections_stalk`, `AlgebraicGeometry.isScalarTower_stalk_residueField`). Localization at the prime of a point and quotient by the local maximal ideal show that its residue field is essentially of finite type over R (`AlgebraicGeometry.essFiniteType_residueField`). The corresponding field extension over the residue field at its image is likewise essentially of finite type (`AlgebraicGeometry.essFiniteType_specResidueField_residueField`). This is used in Step B of Tag 0559.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/FunctionFieldEssFiniteType.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
