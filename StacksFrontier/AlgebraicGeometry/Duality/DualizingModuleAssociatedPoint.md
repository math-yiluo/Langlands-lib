# Nonzerodivisors at associated points of dualizing modules

Module `StacksFrontier.AlgebraicGeometry.Duality.DualizingModuleAssociatedPoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be locally Noetherian and ω a quasi-coherent module whose complex concentrated in degree n is dualizing. If x is an associated point of ω, `Stacks.Duality.isUnit_of_isSMulRegular_of_isAssociatedPoint` proves that every nonzerodivisor t of 𝒪_{X,x} is a unit. The stalk ω_x, placed in degree n, is dualizing and its maximal ideal is associated to ω_x. The local associated-prime criterion rules out regularity of an element of that maximal ideal; thus a nonunit cannot be a nonzerodivisor.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DualizingModuleAssociatedPoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
