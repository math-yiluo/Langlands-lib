# Generators for the inverse-image ideal

Module `StacksFrontier.AlgebraicGeometry.Divisors.IdealSheafBaseChangeGenerators`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let h : Y → X be a morphism of schemes with X affine, and let D be a closed subscheme with quasi-coherent ideal `Eta.idealSheaf D`. `Stacks.Divisors.comapIdealGeneratingSections` constructs global generators of the ideal of the scheme-theoretic inverse image, indexed by Γ(X, ℐ_D). The free module on the global sections maps epimorphically onto the pulled-back ideal sheaf as a module; composing with the epimorphism to the extended ideal gives the generating family. No flatness of h or affineness of Y is required.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/IdealSheafBaseChangeGenerators.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
