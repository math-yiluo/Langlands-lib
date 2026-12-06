# Reading normal singular-point chains as normalized blowups

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.SingularPointBlowupChainResolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a locally Noetherian base, a chain of blowups at singular closed points whose stages satisfy a predicate implying normality agrees up to isomorphism over the base with a sequence of normalized blowups, and its stages are locally Noetherian (`AlgebraicGeometry.exists_normalizedBlowUpSeq_of_singularPointBlowupChain`): each blowup is normal by hypothesis, so it is its own normalized blowup. `AlgebraicGeometry.SingularPointBlowupChain.mono` weakens the predicate imposed on the stages.

Over a normal Nagata base a regular endpoint gives a resolution by normalized blowups (`AlgebraicGeometry.hasResolutionByNormalizedBlowUps_of_singularPointBlowupChain`). Over a normal integral Nagata base of dimension two the composite of such a chain is a modification (`AlgebraicGeometry.isModification_of_singularPointBlowupChain`). The latter assertion does not require that the endpoint be regular.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/SingularPointBlowupChainResolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
