# Reduction of pointwise elementary fibrations to good sections

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.PointwiseAssembly`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a field k, `AlgebraicGeometry.GoodNeighbourhood.IncidenceFromGoodSections` says that on an integral H-projective scheme, good sections of an invertible sheaf through a closed point of a smooth open W of relative dimension `d ≥ 1` give an elementary fibration on a smaller open `U ⊆ W` containing the point. The base is affine, irreducible and smooth of relative dimension `d-1`, and the fibration commutes with the structure morphisms over k.

With this incidence property and `ExistsGoodSections` as hypotheses, `exists_elementaryFibrationNeighbourhood_of_goodSections` obtains such a fibration near any closed point of an irreducible smooth k-scheme of relative dimension `d ≥ 1`. The proof chooses an affine open near the point, embeds it into a normal integral H-projective compactification, applies both hypotheses there, and transports the smaller open and its fibration back along open-immersion isomorphisms. Neither input is proved here.

Reference: SGA 4, Tome 3, Exposé XI, Proposition 3.3.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/PointwiseAssembly.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
