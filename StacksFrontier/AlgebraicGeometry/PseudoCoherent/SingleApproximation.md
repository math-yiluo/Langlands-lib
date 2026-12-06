# Single-degree approximations through cycles

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.SingleApproximation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A map from a module A into the degree-p cycles of a complex L gives a chain map from A placed in degree p (`homFromSingleOfCycles`). If the composite from A to the degree-p cohomology is epi, the resulting chain map is epi on cohomology in that degree (`epi_homologyMap_homFromSingleOfCycles`). This rests on `CategoryTheory.epi_homologyMap_of_epi_cyclesMap_comp_homologyπ`, valid for any morphism of homological complexes in an abelian category: if the map on degree-p cycles followed by the projection to degree-p homology is epi, so is the map on degree-p homology, by naturality of `homologyπ`.

`isPseudoCoherentComplexFrom_of_local_epi_homologyπ` applies this when L has no cohomology above p and every point has a neighbourhood U where such a map to the cycles of the restriction of L to U exists with A a direct summand of a finite free sheaf. The single-degree complex on A is strictly perfect. Above p both cohomologies vanish and in degree p the induced map is epi, giving p-pseudo-coherence of L. The module docstring also announces the same criterion for the object of the derived category that L represents; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/SingleApproximation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_Q_of_local_epi_homologyπ`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
