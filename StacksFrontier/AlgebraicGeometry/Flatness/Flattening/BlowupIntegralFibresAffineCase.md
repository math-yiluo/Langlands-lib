# Flattening over an affine base with basic distinguished open

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.BlowupIntegralFibresAffineCase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a `FlatteningSituation` D with affine base and distinguished open D(s), `AlgebraicGeometry.FlatteningSituation.isSolvable_of_affine_of_basicOpen` proves solvability if F has a basis of a common finite rank r at the generic points of the fibres over D(s). The affine blowup construction supplies an ideal supported on V(s) and a free neighborhood above every point of the blowup. Their union surjects onto the blowup, and the comparison of blowup and strict-transform realizations transfers the property. Finite generation of the ideal on global sections makes it finite type by `AlgebraicGeometry.isFiniteType_of_fg_ideal_top`, using the one-element affine cover, hence the closed centre is finitely presented.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/BlowupIntegralFibresAffineCase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
