# Dualizing quotients along a chain of singular-point blowups

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.DualizingQuotientBlowupChain`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`DualizingQuotientAt A ω f x` says that some dualizing module of `𝒪_{X,x}` is a quotient of `𝒪_{X,x} ⊗_A ω`. `dualizingQuotientAt_id` gives it at every point of `Spec A` (for the identity) by localization of a dualizing module. `dualizingQuotientAt_comp_of_isIso_stalkMap` transports it along a map inducing an isomorphism of stalks, used away from a blowup center. `dualizingQuotientAt_blowUpToBase_of_eq` handles points above the center by comparing the scheme blowup with the maximal-ideal blowup of the center's local spectrum. The stalk-algebra composition and point-congruence identities ensure compatibility of the resulting scalar actions.

For a two-dimensional Noetherian Nagata normal local domain defining a rational singularity with a dualizing module, `dualizingQuotientAt_of_singularPointBlowupChain_of_local` propagates the quotient to every point on a locally Noetherian final scheme of the indicated normal chain. `SingularPointBlowupChain.stalk_situation` supplies the hypotheses at each center: the local ring at a singular point of a stage is again a two-dimensional normal Nagata local domain defining a rational singularity, and the point is closed. The theorem assumes, as the hypothesis `hlocal`, the quotient result on the maximal-ideal blowup for every non-regular two-dimensional Noetherian normal local Nagata domain defining a rational singularity and every dualizing module of it; it proves the chain induction, not that local result.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/DualizingQuotientBlowupChain.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.stalkAlgebraOfSpec_id`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
