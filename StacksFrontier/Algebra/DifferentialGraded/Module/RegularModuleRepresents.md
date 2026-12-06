# Identity restriction and the shift of the regular module

Module `StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleRepresents`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`DifferentialGradedAlgebra.idHom` is the identity of a differential graded algebra. Restriction along it is the identity on the homotopy category by uniqueness of the functor lifted through the homotopy quotient (`restrictScalarsHomotopyFunctor_idHom`). The localization factorization then gives `derivedRestrictionIdIso`: derived restriction along the identity is isomorphic to the identity functor of D(A) = `derivedCategory' A`, the localization at `quasiIsomorphisms'`. Applying shift and degree-zero cohomology gives `shiftedRestrictionIdIso`, identifying the corresponding cohomologies.

The isomorphism `regularShiftCompare` identifies the image in the derived category of the shifted regular module with the shift of its image, composing the quotient and localization shift comparisons. The module docstring also describes the isomorphism Hⁿ(X) ≅ Hom_D(A)(A, X[n]), its naturality and the identification of Hᵏ(A) with the cohomology in D(A) of the regular module; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/RegularModuleRepresents.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 6 are kept. The 9 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.cohomologyEquivDerivedCohomology`, `DifferentialGradedModule.cohomologyIsoHomRegular`, `DifferentialGradedModule.cohomologyLinearEquivHomRegular`, `DifferentialGradedModule.cohomologyLinearEquivHomRegular_cohomologyEquivDerivedCohomology`, `DifferentialGradedModule.cohomologyLinearEquivHomRegular_map_cohomologyEquivDerivedCohomology`, `DifferentialGradedModule.cohomologyLinearEquivHomRegular_naturality`, `DifferentialGradedModule.map_shift_comp_shiftedRestrictionIdIso_hom`, `DifferentialGradedModule.regularSelfDerivedHomData`, `DifferentialGradedModule.restrictScalarsFunctor_idHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
