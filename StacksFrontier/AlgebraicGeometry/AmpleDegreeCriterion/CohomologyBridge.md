# The cohomology map after restricting scalars to a field

Module `StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CohomologyBridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme over `Spec k` with `k` a field, a morphism of module sheaves gives a map on cohomology in each natural degree. `AlgebraicGeometry.cohomologyOverFieldMap_apply` identifies its action on an element with that of the right derived global-sections map before restricting scalars to `k`. Restriction of scalars changes neither the carrier nor the function.

The additive equivalence with abelian-group-valued cohomology, its naturality and the transports of injectivity and surjectivity announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleDegreeCriterion/CohomologyBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 1 are kept. The 8 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.cohomologyOverFieldAddEquivHgroup`, `AlgebraicGeometry.cohomologyOverFieldAddEquivHgroup_naturality`, `AlgebraicGeometry.derivedSectionsForget`, `AlgebraicGeometry.derivedSectionsForget_map_apply`, `AlgebraicGeometry.hfunctorMap_apply_eq_addEquiv_cohomologyOverFieldMap`, `AlgebraicGeometry.injective_hfunctorMap_of_injective_cohomologyOverFieldMap`, `AlgebraicGeometry.rightDerivedEvaluationForgetIso_naturality_apply`, `AlgebraicGeometry.surjective_hfunctorMap_of_surjective_cohomologyOverFieldMap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
