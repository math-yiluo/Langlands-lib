# Finite presentation and flatness after pushforward on opens

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.PushforwardOnOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For finite f : X → Y, quasi-coherent F, and an open V ⊆ Y over which f has finite presentation, `isFinitePresentation_pullback_iff_finitePushforward` equates finite presentation of F restricted to f⁻¹(V) and of f_* F restricted to V. Identify the latter with pushforward along the restricted finite morphism and apply the finite pushforward criterion.

For affine g : X → Y, any f : Y → S, and quasi-coherent F, `isFlatOver_restrict_iff_affinePushforward` equates flatness over an open U of S of the appropriate restrictions of F and g_* F. It uses affine pushforward over the restricted base via the same open comparison. `pushforward_isFinitePresentation_onOpen` and `pushforward_isFlatOver_onOpen` transfer these properties, for an open W of the base neighbourhood of an elementary dévissage, from the pullback of the original module restricted over W to the direct image along π restricted over W. Transfer first across the closed immersion using the dévissage's module isomorphism, then across the finite map. The finite-presentation transport additionally assumes the original structural morphism is locally of finite presentation.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/PushforwardOnOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
