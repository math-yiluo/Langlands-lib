# Exactness of restriction along an open embedding

Module `StacksFrontier.Algebra.Homology.StrictlyPerfectRestrictionOfLE`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Pushforward of presheaves of modules along a continuous functor of sites preserves finite limits (`Stacks.SheafOfModules.preservesFiniteLimits_presheafPushforward`): on the underlying presheaves of abelian groups it is precomposition. The finite-limit statement carries over to sheaves of modules, whose limits are computed on the underlying presheaves (`preservesFiniteLimits_pushforward`).

For an open embedding, module-sheaf restriction is a special case of this pushforward, so it preserves finite limits. It is also left adjoint to the module pushforward along the preimage functor on opens (`Stacks.SheafOfModules.restrictSheafOfModulesAdj`), by the image–preimage adjunction on opens and its ring comparison `pushforwardSheafOfRingsHom`. Consequently restriction preserves finite colimits too (`preservesFiniteColimits_restrictSheafOfModules`).

The specialization to an open `U` of a ringed space `X` applies to `StrictlyPerfect.restrictModules X U` (`preservesFiniteLimits_restrictModules`, `preservesFiniteColimits_restrictModules`). The ring, module and carrier universes stay independent. With homology available in both module categories, `StrictlyPerfect.isZero_homology_restrictComplex` shows that vanishing of cohomology in a given degree persists on restriction to `U`. The module docstring also announces restriction along an inclusion `V ≤ U` of opens, its comparison with iterated restriction and its exactness; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/StrictlyPerfectRestrictionOfLE.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 9 are kept. The 22 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
