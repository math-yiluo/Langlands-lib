# The underived projection formula over an affine base

Module `StacksFrontier.AlgebraicGeometry.Duality.ProjectionFormulaAffineBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

All results are in the namespace `Stacks.AlgebraicGeometry.ProjectionFormula`, for modules over `structureSheafRing` of the underlying ringed spaces, with quasi-coherence passed as explicit hypotheses. Let h : T → S be a morphism with `[IsAffineHom h]` and G a quasi-coherent module on T. Given a presentation `P : H.Presentation` of a module H on S (generating sections and their relations), `isIso_projectionFormulaMap_of_presentation` writes H as the cokernel of a map between free modules and applies the cokernel case to prove that `projectionFormulaMap h G H` : h_*G ⊗ H → h_*(G ⊗ h^*H) is invertible. This step does not require S to be affine.

If `[IsAffine S]` and H is quasi-coherent, `nonempty_presentation_of_isAffine` gives such a presentation, through `S.isoSpec` and the presentation of the module of global sections. The theorem `isIso_projectionFormulaMap_of_isAffine` combines the two: Tag 0FZE for an affine base and quasi-coherent G and H.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/ProjectionFormulaAffineBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
