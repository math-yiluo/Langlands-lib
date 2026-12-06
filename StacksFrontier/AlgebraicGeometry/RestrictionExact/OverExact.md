# Left exact restriction to a slice site

Module `StacksFrontier.AlgebraicGeometry.RestrictionExact.OverExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Restriction of scalars along a ring map preserves finite limits (`preservesFiniteLimits_restrictScalars`). Using sectionwise evaluation and restriction of scalars, `preservesFiniteLimits_presheafPushforward` proves the same for the direct image of presheaves of modules, and `preservesFiniteLimits_pushforward` transfers it, through the forgetful functor to presheaves, to the direct image of sheaves of modules along a continuous functor of sites with a map from the source ring sheaf to the pushforward of the target ring sheaf. These module direct images are additive as well (`additive_presheafPushforward`, `additive_pushforward`).

The slice restriction `SheafOfModules.overFunctor R U` is the direct image along the slice forgetful functor with the identity ring comparison; the file supplies its finite-limit-preservation and additivity instances (`preservesFiniteLimits_overFunctor`, `additive_overFunctor`). The module docstring also announces an explicit isomorphism between the restriction of a kernel and the kernel of the restricted morphism; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RestrictionExact/OverExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RestrictionExact.overKernelIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
