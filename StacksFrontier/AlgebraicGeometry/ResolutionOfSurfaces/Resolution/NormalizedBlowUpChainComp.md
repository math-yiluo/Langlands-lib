# Composing normalized blowup chains

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.NormalizedBlowUpChainComp`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Every normalized blowup chain has a normal endpoint (`NormalizedBlowUpChain.isNormal`). Two successive chains may be composed up to an isomorphism of their final sources over the original base: the starting normalization in the second chain does not change the already normal intermediate endpoint (`exists_normalizedBlowUpChain_comp`). Thus, over a locally Noetherian base, a chain whose endpoint admits a resolution by normalized blowups gives such a resolution of the original base by composition and transfer of regularity along the comparison isomorphism (`hasResolutionByNormalizedBlowUps_of_chain`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/NormalizedBlowUpChainComp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
