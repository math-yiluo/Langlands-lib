# A second closed point in a Jacobson scheme

Module `StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.DegreeTwoGeneration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Jacobson scheme X whose point set is not a subsingleton, `exists_isClosed_singleton_ne` gives a closed point distinct from any given closed point y. Otherwise every closed point would be y, so the closure of the closed points, which is all of X, would lie in the closed set {y}. No projective embedding or generation condition is required.

The module docstring announces the generation of an invertible module from the degree-two hypothesis and the morphism to projective space it gives; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/SeparatingPointsTangentVectors/DegreeTwoGeneration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 1 are kept. The 10 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_fin_generatesStalks_of_surjectsOnDegreeTwo`, `AlgebraicGeometry.exists_hom_projectiveSpaceOver_of_surjectsOnDegreeTwo`, `AlgebraicGeometry.exists_mem_nonvanishingLocus_of_isClosed`, `AlgebraicGeometry.exists_mem_nonvanishingLocus_of_subsingleton`, `AlgebraicGeometry.exists_mem_nonvanishingLocus_of_surjectsOnDegreeTwo`, `AlgebraicGeometry.generatesStalks_id_of_surjectsOnDegreeTwo`, `AlgebraicGeometry.generatesStalks_of_forall_exists_mem_nonvanishingLocus`, `AlgebraicGeometry.maximalIdeal_stalk_eq_bot_of_field`, `AlgebraicGeometry.mem_nonvanishingLocus_of_ne_zero_of_field`, `AlgebraicGeometry.mem_nonvanishingLocus_of_not_vanishesAlong`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
