# Graded sheaf data for relative Proj

Module `StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.Bridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A sheaf of `ℤ`-graded algebras over the structure sheaf of a scheme `S` can be converted to the sheaf graded algebra used by relative Proj if its multiplication is commutative (`IsCommutative`, a heterogeneous equality), its negative-degree pieces have only zero local sections (`VanishesInNegativeDegrees`) and all homogeneous pieces are quasi-coherent. `toSheafGradedAlgebra` keeps the pieces, the multiplication and the unit on each open, rewrites the restriction notation and records the supplied properties. Sectionwise vanishing implies that the corresponding module sheaf is a zero object of `S.Modules` (`isZero_of_forall_eq_zero`, `isZero_piece_of_neg`), which is the form required for the negative-degree pieces. The file converts the algebra data; it does not construct the relative Proj.

The module docstring also lists three equations describing the conversion; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/Bridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 5 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.SheafSymmetricAlgebra.toSheafGradedAlgebra_mul_app`, `Stacks.AlgebraicGeometry.SheafSymmetricAlgebra.toSheafGradedAlgebra_one`, `Stacks.AlgebraicGeometry.SheafSymmetricAlgebra.toSheafGradedAlgebra_piece`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
