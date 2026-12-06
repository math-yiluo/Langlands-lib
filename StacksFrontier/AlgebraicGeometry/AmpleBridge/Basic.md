# Comparing two predicates for ampleness

Module `StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module on a scheme, `Stacks.AmpleBridge.isAmple_iff_isAmple` compares `Stacks.Ample.IsAmple` and `AlgebraicGeometry.Scheme.Modules.StacksIsAmple`. The tensor power comparison identifies the underlying powers, and `isInvertible_tensorPowerModule` gives invertibility in the alternate presentation. A global section and its restriction-compatible family give the same germ and test it against the same maximal-ideal multiple of the stalk, so their nonvanishing loci agree (`nonvanishingLocus_sectionsOfTop`). The affine opens witnessing ampleness therefore agree.

`isRelativelyAmple_iff_isRelativelyAmple` is reflexive in this formulation: its two sides are definitionally the same predicate on the morphism and module. It is not a new criterion for relative ampleness.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleBridge/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AmpleBridge.isInvertible_ringedSpace`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
