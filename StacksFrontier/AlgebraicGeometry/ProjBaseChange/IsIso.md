# Projective space over a ring as base change from the integers

Module `StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R and a natural number n, the polynomial model Proj R[T₀, …, Tₙ] agrees with the model of projective n-space obtained by pulling the integral model back to Spec R.

`isIso_projCompare` proves that the canonical comparison is an isomorphism. `polynomialComparison` packages the inverse comparison with the two projection identities and the canonical coefficient map. On the polynomial side, `awayι_comp_projToSpecCoeff` identifies the structural morphism on D₊(Tᵢ) with the spectrum of the coefficient inclusion into the degree-zero localization. `coordinateProjMap_eq_projMap` identifies the projection to the integral model with Mathlib's graded Proj map.

`exists_isIso_chartCompare` constructs the isomorphism from each polynomial chart to the corresponding base-changed integral chart and exhibits its square over the comparison as a pullback. Changing coefficients gives a pushout of chart rings, which becomes a pullback on spectra. The graded Proj chart square supplies the remaining compatibility with the comparison. The base-changed standard charts cover the target by `iSup_baseChangeOpen_eq_top`, so Zariski locality of isomorphisms yields the global result.

The comparison concerns finitely many variables in the standard grading. `integralChart` presents the integral affine chart as a morphism into `projectiveSpaceAtUniverse`, using coefficients in the universe-lifted integers `ULift ℤ`.

## References

Stacks Project, Tag 01NF and Tag 03GL. Tag 01MY describes the domain-of-definition construction used for the projection.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjBaseChange/IsIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
