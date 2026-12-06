# Power torsion for maps from the ring in one degree

Module `StacksFrontier.RingTheory.Koszul.PowerLift.SingleTorsion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a commutative ring, g in A and E an object of a derived category `D(A)`. `Stacks.Koszul.PowerLift.homPowerTorsion_singleRing`: if every element of `Hᵖ(E)` is killed by some power of g, then every morphism in `D(A)` from A placed in degree p to E is killed by a power of g (`HomPowerTorsion`). The proof evaluates the induced map on `Hᵖ` at the unit, uses `Stacks.Koszul.PowerLift.derivedHomologyMap_smul_id` (the map induced on `Hᵖ` by `r • 𝟙 E` is multiplication by r), and uses that a morphism out of A in degree p is zero when its map on `Hᵖ` is. No fixed model of the derived category is required.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Koszul/PowerLift/SingleTorsion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
