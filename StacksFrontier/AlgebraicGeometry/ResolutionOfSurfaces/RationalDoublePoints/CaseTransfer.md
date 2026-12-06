# Transport of the two quadratic-form cases

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.CaseTransfer`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsCaseTwo` records generators `w₁, w₂, w₃` of the maximal ideal with `w₃² = Σ bₚᵩᵣ wₚwᵩwᵣ`. `isCaseOne_or_isCaseTwo` gives the dichotomy `IsCaseOne A ∨ IsCaseTwo A` for a Noetherian local ring `A` whose graded pieces `𝔪/𝔪²` and `𝔪²/𝔪³` have dimensions three and five over the residue field; `RationalDoublePointSituation.isCaseOne_or_isCaseTwo` applies it in the rational double point situation.

For a ring map sending the maximal ideal onto the target maximal ideal in the sense of ideal extension, `IsCaseTwo.map`, `HasDoubleLineRelation.map`, and `HasDoubleLineRelationUnit.map` transport the generators, relations and ideal-power conditions. `IsCaseOne.map` and `IsGoodCoordinate.map` use additionally a local map inducing a surjective map on residue fields: the resulting residue-field isomorphism transports the non-square predicates. Relations themselves are transported coefficientwise by applying the ring map.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/CaseTransfer.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
