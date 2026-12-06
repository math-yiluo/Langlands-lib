# Global sections from elements of degree zero on Proj

Module `StacksFrontier.AlgebraicGeometry.ProjStalkGlobalSections.GlobalSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a nonnegatively graded commutative ring S and an integer-graded S-module M with a compatible graded action, elements of degree zero give global sections of the structure sheaf and the associated module sheaf on Proj S. The sections are represented by fractions with denominator 1.

`degreeZeroRingToGlobalSections` is the ring map from S₀, obtained from the canonical map of the localization at 1 to sections on D₊(1), which is the whole space. `degreeZeroPieceModule` gives M₀ its S₀-module structure. `degreeZeroToGlobalSections` is the S₀-linear map from M₀ to global sections of the associated sheaf, with scalars acting via the ring map. It assigns the pointwise fraction m/1, with its fraction presentation valid on all of Proj S. Linearity is checked at each point by localization arithmetic.

At any homogeneous prime of Proj S, `degreeZeroRingToGlobalSections_stalk` and `degreeZeroToGlobalSections_stalk` give the corresponding fractions a/1 and m/1 under the stalk identifications. The module stalk equality is expressed in the ambient localized module. The module docstring also announces formulas for the restrictions to standard opens; they are not in the file.

## References

Stacks Project, Tag 01M7.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjStalkGlobalSections/GlobalSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 11 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjStalkGlobalSections.degreeZeroRingToGlobalSections_basicOpen`, `Stacks.AlgebraicGeometry.ProjStalkGlobalSections.degreeZeroToGlobalSections_basicOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
