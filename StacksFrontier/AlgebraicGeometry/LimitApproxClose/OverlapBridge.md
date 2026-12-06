# Rebasing a limiting overlap cone

Module `StacksFrontier.AlgebraicGeometry.LimitApproxClose.OverlapBridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For two opens V, Y of a scheme S, `Scheme.opensRange_homOfLE_inf_left` and `Scheme.opensRange_homOfLE_inf_right` say that the inclusion of V ⊓ Y into V has image `V.ι ⁻¹ᵁ Y`, and into Y has image `Y.ι ⁻¹ᵁ V`. `Scheme.overlapIso` identifies V ⊓ Y, an open of S, with `V.ι ⁻¹ᵁ Y`, an open of V, by the isomorphism of the inclusion onto its image; `Scheme.overlapIso_hom_ι` says that its composite with the inclusion into V is the inclusion of V ⊓ Y into V.

`coneExtend` precomposes the legs of a cone with a morphism into its vertex, and `isLimitConeExtend` says that the result is limiting when the original cone is and the morphism is an isomorphism.

Let p be a cone with vertex V over a diagram D, and W a family of opens of the stages compatible by inverse image, each leg pulling W back to `V.ι ⁻¹ᵁ Y`. `overlapCone` restricts the legs and moves the vertex to V ⊓ Y along the overlap isomorphism. `overlapCone_app_comp_ι` says that its legs followed by the inclusions of the W j are the original legs after the inclusion of V ⊓ Y into V. `isLimitOverlapCone` makes it limiting, given that the restricted cone with vertex `V.ι ⁻¹ᵁ Y` is limiting.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxClose/OverlapBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
