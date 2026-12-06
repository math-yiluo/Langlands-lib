# Morphisms between two étale charts over a presheaf

Module `StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartBridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Suppose a chart represented by U factors through one represented by W via a site morphism U → W, and both charts are representable étale over the same presheaf. Then, by `AlgebraicGeometry.Space.etale_of_comp_etale_chart`, the underlying morphism of schemes U → W is étale. The pullback of the two charts is represented by a scheme and both projections are étale. The factorization gives a section of the projection to U. This section is étale by cancellation against that projection, and its composite with the other projection is the desired morphism.

The module docstring also announces the transfer of Stacks 03MJ from represented base changes to étale charts and its application to Stacks 03KN, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Spaces/EtaleChartBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Space.isLocallyOfFiniteType_mapDesc'`, `AlgebraicGeometry.Space.isLocallyQuasiFinite_mapDesc'`, `AlgebraicGeometry.Space.presheafImpliesHoldsOnEveryEtaleChart_locallyOfFiniteType`, `AlgebraicGeometry.Space.presheafImpliesHoldsOnEveryEtaleChart_locallyQuasiFinite`, `AlgebraicGeometry.Space.presheafImpliesHoldsOnEveryEtaleChart_of_etale_le`, `AlgebraicGeometry.Space.presheafImpliesHoldsOnEveryEtaleChart_of_etale_precomp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
