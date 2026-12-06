# Restriction commutes with ordinary direct image

Module `StacksFrontier.AlgebraicGeometry.LocalCohomology.PushforwardCoherence.RestrictPushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes `f` and an open V of the target, `schemePushforwardRestrictIso` shows that restricting the direct image to V is naturally isomorphic to restricting first to the inverse image of V and then taking direct image along the restricted morphism `f ∣_ V` (Tag 01E5). `schemeRestrictFunctor_eq_moduleRestriction` identifies the scheme restriction functor with the ringed-space one, and `ringedRestrictEq` identifies the sheafed-space morphism underlying `f ∣_ V` with the ringed-space restricted morphism, by cancelling the monomorphic inclusion of the open subspace. The ringed-space restriction comparison then gives the isomorphism. This is a comparison of underived functors.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LocalCohomology/PushforwardCoherence/RestrictPushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
