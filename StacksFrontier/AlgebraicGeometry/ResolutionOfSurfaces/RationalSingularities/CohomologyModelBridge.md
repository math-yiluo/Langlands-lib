# Comparing vanishing of structure-sheaf cohomology in two models

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.CohomologyModelBridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Vanishing of the cohomology of the underlying abelian structure sheaf is equivalent to vanishing of the corresponding right derived functor of module-valued global sections of the unit module, in every degree (`subsingleton_sheafH_unit_iff_isZero_rightDerived_evaluation`). The proof uses the existing cohomology comparisons on the terminal open; the underlying abelian sheaf of the unit module is the one used for the structure sheaf.

Specializing to degree one compares the vanishing condition in `DefinesRationalSingularity` with the module-valued H¹ (`isZeroFirstStructureSheafCohomology_iff_isZero_rightDerived`). Restriction of scalars to the chosen base ring does not change whether the carrier is a subsingleton (`subsingleton_firstCohomologyAsBaseModule_iff`), so for a domain `DefinesRationalSingularity` holds exactly when the base-module H¹ vanishes for every normal modification (`definesRationalSingularity_iff_subsingleton_firstCohomologyAsBaseModule`). The same criterion compares with the integer-indexed derived-functor model by its indexing isomorphism (`isZeroFirstStructureSheafCohomology_iff_isZero_firstCohomologyStructureSheaf`). These equivalences compare vanishing, rather than proving it for an arbitrary scheme.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/CohomologyModelBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
