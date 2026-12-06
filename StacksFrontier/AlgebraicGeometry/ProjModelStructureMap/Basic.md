# Properness of the polynomial Proj model over its coefficient ring

Module `StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R, `Stacks.ProjectiveCohomology.polyDegreeZeroHom` is the inclusion of R, as the constants, into the degree-zero part of the total-degree grading of `R[T₀, …, Tₙ]`. It is an isomorphism (`isIso_polyDegreeZeroHom`) because homogeneous polynomials of degree zero are constants. `projModelToSpec` is the canonical map from Proj to the spectrum of the degree-zero subring followed by the spectrum map of this isomorphism (`projModelToSpec_eq`).

The morphism is proper (`isProper_projModelToSpec`), by properness of the canonical Proj map for a finite-type algebra over its degree-zero part. `AlgebraicGeometry.isProper_terminal_from_projectiveSpaceAtUniverse` also records properness of the integral projective-space model over the terminal scheme. The module docstring also announces a Čech computation of cohomology and finiteness results for cohomology over a field on this model; those are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjModelStructureMap/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 6 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveCohomology.finiteDimensional_cohomologyOverField_projModel_of_finiteDimensional_cechHomology`, `Stacks.ProjectiveCohomology.forall_finiteDimensional_cohomologyOverField_projModel_of_cechHomology`, `Stacks.ProjectiveCohomology.forall_finiteDimensional_cohomologyOverField_projModel_of_epi_biprodPow`, `Stacks.ProjectiveCohomology.forall_finiteDimensional_cohomologyOverField_projModel_of_le`, `Stacks.ProjectiveCohomology.forall_finiteDimensional_cohomologyOverField_twistingSheaf_of_cechHomology`, `Stacks.ProjectiveCohomology.projModelRightDerivedCechIso`, `Stacks.ProjectiveCohomology.projModelSpecZeroIso`, `Stacks.ProjectiveCohomology.toSpecZero_comp_projModelSpecZeroIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
