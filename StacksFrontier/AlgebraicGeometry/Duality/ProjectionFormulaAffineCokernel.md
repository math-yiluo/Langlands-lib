# Cokernels in the projection formula for an affine morphism

Module `StacksFrontier.AlgebraicGeometry.Duality.ProjectionFormulaAffineCokernel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

All four results are in the namespace `Stacks.AlgebraicGeometry.ProjectionFormula`. Modules are over `structureSheafRing` of the underlying ringed spaces, and quasi-coherence hypotheses are explicit arguments. Let h : T → S be a morphism with `[IsAffineHom h]` and G a quasi-coherent module on T.

`isQuasicoherent_pullbackTensor` shows that G ⊗ h^*H is quasi-coherent when G and H are; it needs no affineness. For a morphism g : H₁ → H₂ of quasi-coherent modules on S, `isColimitMapCoconePullbackTensorPushforwardFunctorCokernel` shows that the target functor H ↦ h_*(G ⊗ h^*H) carries a colimit cocone of `parallelPair g 0` to a colimit cocone: pullback and tensor preserve the cokernel, and affine pushforward preserves cokernels of morphisms between quasi-coherent modules.

The projection-formula map is natural in H, and the source functor H ↦ h_*G ⊗ H preserves cokernels. Thus `isIso_projectionFormulaMap_cokernel_of_isAffineHom` propagates invertibility of `projectionFormulaMap h G` from H₁ and H₂ to `cokernel g`. Since the map is invertible on coproducts of copies of 𝒪_S, `isIso_projectionFormulaMap_of_freePresentation_of_isAffineHom` gives it for any H isomorphic to the cokernel of a map between two such coproducts, given as colimit cofans. The proof does not assume right exactness of pushforward on arbitrary modules.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 VIB 11.1 | `isIso_projectionFormulaMap_of_freePresentation_of_isAffineHom` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/ProjectionFormulaAffineCokernel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
