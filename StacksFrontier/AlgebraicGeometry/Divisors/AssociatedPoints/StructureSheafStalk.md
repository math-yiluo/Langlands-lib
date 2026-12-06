# Stalk of the structure sheaf as a module

Module `StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.StructureSheafStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.structureSheafModule` regards the structure sheaf of a scheme X as a module over itself. At any x ∈ X, `AlgebraicGeometry.structureSheafStalkLinearEquiv` identifies the stalk of this module with 𝒪_{X,x}, linearly over 𝒪_{X,x}. The rank-one stalk equivalence `LocallyFreeRank.unitStalkLEquiv` over the underlying ring-valued presheaf is transported along the equivalence of ring stalks `SemilinearStalk.commStalkRingEquiv`; `SemilinearStalk.comm_smul_eq` identifies the two scalar actions. The comparison of these ring stalks on germs, which the module docstring lists as a main result, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/StructureSheafStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.commStalkRingEquiv_germ`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
