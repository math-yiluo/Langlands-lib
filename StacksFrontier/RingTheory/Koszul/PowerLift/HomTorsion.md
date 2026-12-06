# Power torsion in Hom along distinguished triangles

Module `StacksFrontier.RingTheory.Koszul.PowerLift.HomTorsion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.Koszul.PowerLift.HomPowerTorsion g X E`, for objects of an R-linear category and g in R, means each morphism `X → E` is killed by some power of g; the power can depend on the morphism. `HomPowerTorsion.of_iso` shows invariance under isomorphism of the source. In an R-linear pretriangulated category, `HomPowerTorsion.of_distTriang₂` gets power torsion out of the second vertex of a distinguished triangle from power torsion out of the first and third: Hom exactness factors a power of g times the morphism through the third vertex. `HomPowerTorsion.of_distTriang₃` applies this to the rotated triangle, using the second vertex and the shift by one of the first.

The module docstring also announces the first-vertex case and a factorization lemma for the Koszul lifting argument of Tag 08E3; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Koszul/PowerLift/HomTorsion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 5 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Koszul.PowerLift.HomPowerTorsion.of_distTriang₁`, `Stacks.Koszul.PowerLift.HomPowerTorsion.of_isZero`, `Stacks.Koszul.PowerLift.exists_factor_of_homPowerTorsion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
