# Local dimension across a closed map with a one-point fibre

Module `StacksFrontier.AlgebraicGeometry.Descent.Germs.FiniteLocalDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a continuous closed surjection between quasi-sober T₀ spaces that is injective on specializations, `topologicalKrullDimAt_eq_of_isClosedMap_of_specializes_injective` proves equality of local dimensions at a point and its image when the fibre there consists of that point alone. The one-point fibre and closedness let neighborhoods of the point be compared with inverse images of neighborhoods downstairs. The dimension bounds then follow by comparing specialization chains using the hypotheses on the map.

For a scalar tower `R → S → M`, `Module.annihilator_eq_comap_annihilator` identifies the annihilator over `R` with contraction of the annihilator over `S`. If `M` is finite over both rings, `Module.comap_mem_support` shows that primes in its support over `S` contract to primes in its support over `R`. The file does not assert a local-dimension equality for module supports over integral ring extensions.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/Germs/FiniteLocalDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `IsClosedMap.restrictOfIsClosed`, `Module.topologicalKrullDimAt_support_eq_of_isIntegral`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
