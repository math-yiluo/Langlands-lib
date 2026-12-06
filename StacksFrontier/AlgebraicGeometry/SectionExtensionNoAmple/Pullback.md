# Pointwise nonvanishing under pullback

Module `StacksFrontier.AlgebraicGeometry.SectionExtensionNoAmple.Pullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The condition `HasPointwiseNonvanishing` on invertible L holds if every point belongs to the nonvanishing open of a global section of some positive tensor power (`Stacks.SectionExtensionNoAmple.hasPointwiseNonvanishing_of_forall_mem_powNonvanishingOpen`). The section-ring comparison supplies a homogeneous element with the same locus.

If M is ample and invertible on S, then `f^*M` satisfies the condition for every morphism `f : X ⟶ S` (`hasPointwiseNonvanishing_pullbackModule_of_isAmple`). Choose the section at the image of the point, then pull back: its nonvanishing locus is the inverse image of the original one. The conclusion does not assert ampleness of `f^*M` or affineness of those inverse-image opens.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionExtensionNoAmple/Pullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
