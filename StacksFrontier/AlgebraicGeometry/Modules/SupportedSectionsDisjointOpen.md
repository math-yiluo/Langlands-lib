# Supported sections on an open disjoint from the support set

Module `StacksFrontier.AlgebraicGeometry.Modules.SupportedSectionsDisjointOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module F on X, a subset Z ⊆ X, and an open W disjoint from Z, `supportedSections_restrict_isZero` proves that the subsheaf of sections supported in Z restricts to zero on W: all germs of its sections at points of W vanish, so the sections are zero. `supportedSections_pullback_isZero` transfers this along the comparison between restriction and pullback by the inclusion of W. Since pullback preserves cokernels, `isIso_pullback_supportedSections_quotient` makes the pullback of the quotient projection by the supported subsheaf an isomorphism; after pullback it is the cokernel of a map from the zero object.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/SupportedSectionsDisjointOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
