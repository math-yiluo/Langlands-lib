# Comparing vanishing in two cohomology models

Module `StacksFrontier.AlgebraicGeometry.Variety.EulerChar.CohomologyComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any module sheaf F on a scheme X with a morphism f : X ⟶ Spec k to the spectrum of a field, `AlgebraicGeometry.isZero_cohomologyOverField_iff_isZero_hgroup` says that the k-vector space `cohomologyOverField k f F i` is zero exactly when the abelian group `Hgroup X.ringCatSheaf ⊤ i F` is zero. Forgetting the module structure over the global sections relates derived evaluation to additive sheaf cohomology (`Stacks.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso`), while restriction of scalars to the base field does not change the underlying additive group. Hence vanishing is equivalent in the two models, without a properness hypothesis.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/EulerChar/CohomologyComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
