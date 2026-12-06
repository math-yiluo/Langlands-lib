# Projective chart maps from sections of an invertible sheaf

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceSections.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let s₀,…,sₙ be global sections of an invertible sheaf on a scheme. On the nonvanishing open of sᵢ (`nonvanishingChart`), it trivializes the sheaf; `chartRatio` takes the quotient sₖ/sᵢ as a function on that open. Evaluating each homogeneous variable at the corresponding quotient, with coefficients mapped by the unique ring map `baseHom` out of `ULift ℤ`, gives `chartHom`, and the image of the irrelevant ideal is the unit ideal since the i-th quotient is 1 (`chartRatio_self`, `map_irrelevant_chartHom_eq_top`).

The resulting `chartMorphism` maps that open to integral projective space. The inverse image of the standard open of coordinate Tₖ is the nonvanishing open of sₖ/sᵢ in the source chart (`chartMorphism_preimage_basicOpen`). The file constructs individual chart morphisms, not their gluing to a global morphism. The module docstring also announces a lift of morphisms to projective space over a base and the covering of the scheme by the nonvanishing loci of a generating family; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceSections/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 11 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.projectiveSpaceOver.liftAtUniverse`, `AlgebraicGeometry.projectiveSpaceOver.liftAtUniverse_fst`, `AlgebraicGeometry.projectiveSpaceOver.liftAtUniverse_toIntegralAtUniverse`, `AlgebraicGeometry.projectiveSpaceOver.lift_eq_liftAtUniverse`, `Stacks.ProjectiveSpaceSections.iSup_nonvanishingOpen_eq_top`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
