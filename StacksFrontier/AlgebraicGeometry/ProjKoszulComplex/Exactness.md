# Exactness of the Koszul complex on polynomial Proj

Module `StacksFrontier.AlgebraicGeometry.ProjKoszulComplex.Exactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`acyclic_koszulComplex` proves exactness in every degree of the twisted Koszul complex of all homogeneous coordinates on polynomial projective space, over any commutative coefficient ring. Each point belongs to some coordinate open D₊(Xᵢ). At such a point, trivializing each twisting stalk with Xᵢ expresses the differential as the Koszul matrix of the ratios Xₖ/Xᵢ in the local ring.

The i-th ratio equals 1. The elementary Koszul contraction for a sequence with an entry 1 makes every cocycle a coboundary. The file uses this to prove `acyclic_stalk_koszulComplex` and then passes from exactness of all stalk complexes to exactness of the sheaf complex.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjKoszulComplex/Exactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 19 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjKoszulComplex.koszulStalkCoord_add`, `Stacks.AlgebraicGeometry.ProjKoszulComplex.twistStalkEquivX_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
