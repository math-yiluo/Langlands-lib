# Finite presentation of a binary biproduct

Module `StacksFrontier.AlgebraicGeometry.Modules.FinitePresentationBiproduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The construction `presentationOfLE` restricts a presentation of a module over U to a smaller open V; the restriction functor preserves the needed colimits and the unit, so the presentation stays finite if it was finite (`isFinite_presentationOfLE`). The isomorphism `overBiprodIso` identifies restriction of a biproduct with the biproduct of the restrictions.

For two finitely presented modules on a scheme, `isFinitePresentation_biprod` covers X by the pairwise intersections of their presenting opens, restricts both presentations to each intersection and takes their biproduct there, transported along `overBiprodIso`. The generators and relations of a biproduct of two finite presentations are again finite, giving finite presentation of the biproduct.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/FinitePresentationBiproduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
