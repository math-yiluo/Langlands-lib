# Stalk and residue-field comparisons

Module `StacksFrontier.AlgebraicGeometry.Blowup.FiniteOverLocalDimensionOne`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If `f : X ⟶ Y` restricts to an isomorphism over an open `U`, `isIso_stalkMap_of_isIso_morphismRestrict` gives an isomorphism on stalks at any point above `U` by the restriction–stalk comparison. An invertible stalk map induces an isomorphism on residue fields, and `isAlgebraic_residueField_of_isIso_stalkMap` records the resulting algebraic extension. For a commutative local ring `R`, `ringKrullDim_stalk_closedPoint` identifies the dimension of the stalk of `Spec R` at the closed point with `dim R`: the stalk is the localization at the maximal ideal and has its height. The module docstring announces that the blowup of the spectrum of a Noetherian local ring of dimension at most one is finite over it; that theorem is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/FiniteOverLocalDimensionOne.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isFinite_blowUpToBase_of_ringKrullDim_le_one`, `AlgebraicGeometry.isFinite_of_isFinite_morphismRestrict_top`, `AlgebraicGeometry.isNoetherianRing_stalk_closedPoint`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
