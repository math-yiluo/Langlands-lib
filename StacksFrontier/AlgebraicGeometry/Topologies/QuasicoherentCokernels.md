# Transport of presentations along a module isomorphism

Module `StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentCokernels`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`uliftForPresentationMap` applies a morphism of module sheaves to sections inside the universe lift. `uliftForPresentationMap_id` and `uliftForPresentationMap_comp` give identity and composition, yielding `uliftForPresentationMapIso` for a sheaf isomorphism.

`HasGlobalPresentation.of_iso` transports the presenting cokernel to the new target along the lifted isomorphism while leaving its generators and relations unchanged. `IsQuasicoherentOnSite.of_iso` does so after restriction to the covering slices, so the corresponding object property is closed under isomorphisms. These are statements of transport along isomorphisms; the cokernel step announced in the module docstring is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Topologies/QuasicoherentCokernels.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 10 are kept. The 5 left out are not needed by the results for which the extract is made: `CategoryTheory.Limits.coprod_desc_comp_comp_eq_zero`, `CategoryTheory.Limits.isColimitCokernelCoforkCompOfLift`, `SheafOfModules.HasGlobalPresentation.exists_epi_of_isColimit_cofan`, `SheafOfModules.HasGlobalPresentation.of_isColimit_cokernelCofork_of_lift`, `SheafOfModules.isColimitCofanSumOfBinaryCofan`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
