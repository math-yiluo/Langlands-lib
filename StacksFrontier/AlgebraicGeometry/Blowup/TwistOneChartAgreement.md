# Agreement of twisting comparisons on two charts

Module `StacksFrontier.AlgebraicGeometry.Blowup.TwistOneChartAgreement`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a degree-one element `f` of a graded ring, `twistOneCoeff` sends a section of `𝒪(1)` on an open inside `D₊(f)` to its coefficient relative to the trivializing section. It is additive, linear over the functions on that open, and compatible with restriction. Its defining pointwise identity recovers the section after multiplying the coefficient by the trivializing value.

On an overlap of the charts for `f` and `g`, `twistOneCoeff_mul_comm` shows that the two coefficients multiplied by functions `u` and `v` agree if `u` times the trivializing value for `g` equals `v` times that for `f` pointwise. The proof multiplies by both trivializing values and uses their invertibility in the localizations. `algebraMap_mul_trivializingFun_comm` derives the cross identity for constant fractions from the corresponding ring identity.

`AlgebraicGeometry.twistOneCoeff_mul_chartBaseSectionRes_comm` applies this inside one chart of the blowup of an arbitrary scheme X along a quasi-coherent ideal sheaf ℐ: the `Proj` of `(reesSituation ℐ).sectionRingGrading U` over an affine open U. For two sections `a`, `a'` of the centre on U and an open W inside both `D₊(a⁽¹⁾)` and `D₊(a'⁽¹⁾)`, dividing by `a⁽¹⁾` and multiplying by the pullback of `a` agrees with dividing by `a'⁽¹⁾` and multiplying by the pullback of `a'`. Thus the comparisons of `𝒪(1)` with the exceptional ideal agree on such overlaps.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/TwistOneChartAgreement.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
