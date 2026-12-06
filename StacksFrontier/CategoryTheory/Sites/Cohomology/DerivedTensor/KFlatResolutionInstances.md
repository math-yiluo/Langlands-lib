# K-flat left resolutions for the two tensor localizers

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.KFlatResolutionInstances`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The instances `kFlatLocalizer_hasLeftResolutions` and `kFlatLocalizerLeft_hasLeftResolutions` register that the two K-flat localizers for sheaf tensor admit left resolutions: each cochain complex receives a quasi-isomorphism from a complex satisfying the appropriate K-flatness condition. The second instance uses the same resolution and transports its K-flatness to the other slot.

The site-object and morphism universes can differ from the shared universe of ring and module sections; weak sheafification, the local-bijection condition, tensor additivity and existence of totals are assumed. “Left resolution” concerns the direction of the quasi-isomorphism, not which tensor slot is tested for K-flatness.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/KFlatResolutionInstances.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
