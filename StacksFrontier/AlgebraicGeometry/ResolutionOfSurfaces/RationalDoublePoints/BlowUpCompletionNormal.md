# Conditional normality after blowing up a completed local ring

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.BlowUpCompletionNormal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`BlowUpMaximalIdealIsNormal` states the implication of Tag 0B4Z from a two-dimensional local normal Nagata domain defining a rational singularity to normality of its maximal-ideal blowup. The module uses that implication as a hypothesis.

For a two-dimensional Noetherian local ring whose completion is a normal domain defining a rational singularity, the completion is again two-dimensional and is Nagata. Thus the assumed implication applies to its blowup, which is normal (`isNormal_blowUp_maximalIdeal_adicCompletion`). This in turn gives a normal domain after completing the local ring at any closed point of the maximal-ideal blowup of the original two-dimensional local normal Nagata domain (`isNormalDomain_adicCompletion_stalk_blowUp_maximalIdeal_of_rationalSingularity`). Rationality of the completion and the Tag 0B4Z implication are supplied, not proved; rationality of the original ring is not used by the latter proof. The module docstring also announces a variant from integral closedness of the affine blowup algebras, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/BlowUpCompletionNormal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isNormal_blowUp_maximalIdeal_adicCompletion_of_isIntegrallyClosed`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
