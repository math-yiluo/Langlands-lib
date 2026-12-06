# Degree-zero localization commutes with base localization

Module `StacksFrontier.AlgebraicGeometry.RelativeProjGlue.Algebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A degree-zero element of a nonnegatively graded ring that is a unit in the whole ring is already a unit in degree zero (`isUnit_of_isUnit_coe`): take the degree-zero component of its inverse. `val_fromZeroRingHom` computes the map from degree zero to a homogeneous localization in the ambient localization.

If ψ : A → B is a graded map identifying B with localization of A at a degree-zero element s, then `isLocalization_away_map` compares the degree-zero homogeneous localizations at a homogeneous f, of any degree, and its image. The latter is the localization of the former at s/1. The proof uses the degree-zero unit criterion for the image of s, and the existence and equality clauses by clearing powers of s while keeping the fractions in degree zero.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjGlue/Algebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
