# Chains of normalized point blowups and individual base changes

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.ModifyingLocalRings.NormalizedPointBlowupSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`FactorsAsNormalizedPointBlowups` expresses factorization, up to an isomorphism of the source over the base, by a finite chain of normalized blowups at closed centres whose images lie in a specified subset (the inductive predicate `NormalizedPointBlowupChain`). The identity is the empty chain, and appending a normalized blowup at such a centre extends the chain. Normalization is transported along scheme isomorphisms, and a normalized point blowup of a normal scheme restricts to an isomorphism off the centre.

For a flat preimmersion, `exists_isPullback_normalization_blowUpToBase_comap` proves that blowing up the pulled-back ideal and normalizing yields the base change of blowing up the original ideal and normalizing, with the component-finiteness hypotheses for normalization. It pastes the blowup comparison with the flat-preimmersion comparison for normalization. The closed-point variant `exists_isPullback_normalizedBlowUp_comap` requires that the pulled-back reduced ideal really be the ideal of the given reduced closed point.

The module docstring also announces normality of the schemes of a chain and the localization of an entire chain at the distinguished points (both directions of Tag 0BFZ); these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/ModifyingLocalRings/NormalizedPointBlowupSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 15 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.FinitePresentationAwayPointsSituation.factorsAsNormalizedPointBlowups_of_baseChange_iso`, `AlgebraicGeometry.FinitePresentationAwayPointsSituation.factorsAsNormalizedPointBlowups_of_corresponds`, `AlgebraicGeometry.FinitePresentationAwayPointsSituation.factorsAsNormalizedPointBlowups_pullback`, `AlgebraicGeometry.factorsAsNormalizedPointBlowups_of_overIso`, `AlgebraicGeometry.factorsAsNormalizedPointBlowups_pullback_fromSpecStalk`, `AlgebraicGeometry.factorsAsNormalizedPointBlowups_pullback_fromSpecStalk_of_factors`, `Stacks.ResolutionOfSurfaces.NormalizedPointBlowupChain.isNormal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
