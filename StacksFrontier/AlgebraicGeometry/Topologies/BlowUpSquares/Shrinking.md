# Pullback of an ideal sheaf vanishes exactly when contained in the kernel

Module `StacksFrontier.AlgebraicGeometry.Topologies.BlowUpSquares.Shrinking`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.le_ker_iff_comap_eq_bot`: for a morphism f : Y → X and an ideal sheaf J on X, the inverse image of J is zero if and only if J is contained in the kernel ideal sheaf of f. The kernel is the direct image of the zero ideal, and the ideal-sheaf image and inverse image satisfy the relevant order adjunction. The module docstring also announces equivalences for smaller almost blowup squares, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Topologies/BlowUpSquares/Shrinking.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.idealMapSubschemeIso`, `AlgebraicGeometry.ker_comap_self`, `AlgebraicGeometry.le_supportedSectionsIdeal_iff_isAlmostBlowUpSquare`, `AlgebraicGeometry.supportedSectionsIdeal_map_of_restrict_isIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
