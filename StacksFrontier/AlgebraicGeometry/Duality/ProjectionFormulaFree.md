# Coproducts and free modules in the projection formula

Module `StacksFrontier.AlgebraicGeometry.Duality.ProjectionFormulaFree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

All declarations are in the namespace `Stacks.AlgebraicGeometry.ProjectionFormula`. Fix a scheme morphism h : T → S and a sheaf of modules G on T, over `structureSheafRing T.toRingedSpace`. The definitions `tensorPushforwardFunctor` and `pullbackTensorPushforwardFunctor` package the two functors H ↦ h_*G ⊗ H and H ↦ h_*(G ⊗ h^*H), with `_obj` and `_map` lemmas. The natural transformation `projectionFormulaNatTrans` has `projectionFormulaMap h G H` as its component (`projectionFormulaNatTrans_app`).

`preservesColimitsOfShape_tensorPushforwardFunctor` shows that the first functor preserves coproducts indexed by ι : Type u, since tensoring preserves colimits (Tag 05NB). For `[QuasiCompact h]`, `preservesColimitsOfShape_modulePushforward` states that underived pushforward preserves such coproducts. Since pullback is a left adjoint, `isColimitMapCoconePullbackTensorPushforwardFunctor` concludes that the second functor takes colimit cocones of discrete diagrams to colimit cocones. Hence the map is invertible on a coproduct if it is invertible on each summand (`isIso_projectionFormulaMap_of_isColimit_cofan`).

With the structure-sheaf case `isIso_projectionFormulaMap_unit` this gives `isIso_projectionFormulaMap_free` for a coproduct of copies of the structure sheaf. This requires quasi-compactness of h, not affineness or quasi-coherence of G.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/ProjectionFormulaFree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
