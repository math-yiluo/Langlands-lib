# Čech models for module-valued cohomology

Module `StacksFrontier.AlgebraicGeometry.TwistCohomologyFiniteness.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a cover of an open U for which the intersection indexed by each nonempty finite tuple is affine, `rightDerivedEvaluationCechHomologyIso` identifies degree-p right derived evaluation on a quasi-coherent module with the degree-p homology of the Čech complex. Affine acyclicity gives the Čech-to-derived comparison, and the derived indexing comparison transports it to ordinary right derived functors.

For a scheme `X` with a morphism `f : X ⟶ Spec k` to a field and such a cover of `⊤`, `cohomologyOverFieldCechHomologyIso` identifies `cohomologyOverField k f F p` with the Čech homology viewed as a `k`-module, by restricting scalars in this isomorphism along `cohomologyOverFieldSectionRingHom : k →+* Γ(X, ⊤)`. The statements identify cohomology groups; they do not assert finiteness. The module docstring announces finite-dimensionality results on projective space that are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistCohomologyFiniteness/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 3 are kept. The 10 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.cohomologyOverField_eq`, `AlgebraicGeometry.finiteDimensional_cohomologyOverField_of_finiteDimensional_cechHomology`, `AlgebraicGeometry.finiteDimensional_cohomologyOverField_of_isZero_Hgroup`, `AlgebraicGeometry.finiteDimensional_cohomologyOverField_projectiveSpace_of_lt`, `AlgebraicGeometry.finiteDimensional_restrictScalars_of_isZero`, `AlgebraicGeometry.forall_finiteDimensional_cohomologyOverField_of_epi_biprodPow_of_le_of_isZero_Hgroup`, `AlgebraicGeometry.forall_finiteDimensional_cohomologyOverField_of_le_of_isZero_Hgroup_of_lt`, `AlgebraicGeometry.forall_finiteDimensional_cohomologyOverField_projectiveSpace_of_cechHomology`, `AlgebraicGeometry.forall_finiteDimensional_cohomologyOverField_projectiveSpace_of_epi_biprodPow`, `AlgebraicGeometry.forall_finiteDimensional_cohomologyOverField_projectiveSpace_of_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
