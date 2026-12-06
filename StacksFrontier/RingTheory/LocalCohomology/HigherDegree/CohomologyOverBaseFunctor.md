# Global sections over the base ring

Module `StacksFrontier.RingTheory.LocalCohomology.HigherDegree.CohomologyOverBaseFunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme over `Spec A`, `baseScalars` is the structure map from `A` to the ring of global functions. `sectionsOverBase` evaluates a sheaf of modules at the top open and restricts scalars along this map. `evaluationTop_additive` is the instance that evaluation at the top open is additive. The sections live in the module universe `max u v`, which may exceed the universe `u` of the scheme. The module docstring describes right derived functors of `sectionsOverBase` and a reduction for Stacks 0DWR; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/HigherDegree/CohomologyOverBaseFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 3 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.LocalCohomology.cohomologyOverBaseFunctor`, `Stacks.LocalCohomology.cohomologyOverBaseFunctor_complementZeroLocus`, `Stacks.LocalCohomology.cohomologyOverBaseIsoOfIso`, `Stacks.LocalCohomology.cohomologyOverBaseIsoRightDerived`, `Stacks.LocalCohomology.cohomologyOverBaseLinearEquivOfIso`, `Stacks.LocalCohomology.complementGlobalSectionsFunctor_additive`, `Stacks.LocalCohomology.nonempty_cohomologyOverBase_iso_of_complementTilde`, `Stacks.LocalCohomology.rightDerivedSectionsOverBaseIso`, `Stacks.LocalCohomology.sectionsOverBase_additive`, `Stacks.LocalCohomology.sectionsOverBase_complementZeroLocus`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
