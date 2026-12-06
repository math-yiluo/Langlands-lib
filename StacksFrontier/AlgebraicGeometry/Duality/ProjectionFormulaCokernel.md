# Isomorphism and finite-colimit tools for the projection formula

Module `StacksFrontier.AlgebraicGeometry.Duality.ProjectionFormulaCokernel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In `CategoryTheory.NatTrans`, `stacks_isIso_app_of_iso` shows that a natural transformation invertible at one object is invertible at any isomorphic object. `stacks_isIso_app_of_isColimit_mapCocone` propagates invertibility from all objects of a diagram to the vertex of a cocone when both functors take the cocone to a colimit; the two mapped colimit witnesses are explicit arguments, not instances.

In `Stacks.AlgebraicGeometry.ProjectionFormula`, for h : T → S and a module G on T, `preservesFiniteColimits_tensorPushforwardFunctor` proves that the source functor H ↦ h_*G ⊗ H preserves finite colimits, since tensoring preserves colimits (Tag 05NB). `isColimitMapCoconeTensorPushforwardFunctorFinite` is the resulting colimit witness for a finite diagram, and `isIso_projectionFormulaMap_of_iso` transports invertibility of `projectionFormulaMap h G` along an isomorphism H ≅ H'.

The module docstring also announces right exactness of the target functor, the dévissage steps at a finite colimit and at a cokernel, and the projection formula at a module presented by free modules, in general and for a closed immersion; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/ProjectionFormulaCokernel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 5 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjectionFormula.isColimitMapCoconePullbackTensorPushforwardFunctorFinite`, `Stacks.AlgebraicGeometry.ProjectionFormula.isIso_projectionFormulaMap_cokernel`, `Stacks.AlgebraicGeometry.ProjectionFormula.isIso_projectionFormulaMap_cokernel_of_isClosedImmersion`, `Stacks.AlgebraicGeometry.ProjectionFormula.isIso_projectionFormulaMap_of_freePresentation`, `Stacks.AlgebraicGeometry.ProjectionFormula.isIso_projectionFormulaMap_of_freePresentation_of_isClosedImmersion`, `Stacks.AlgebraicGeometry.ProjectionFormula.isIso_projectionFormulaMap_of_isColimit`, `Stacks.AlgebraicGeometry.ProjectionFormula.preservesFiniteColimits_modulePullback`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.NatTrans.isIso_app_of_isColimit_mapCocone` is `CategoryTheory.NatTrans.stacks_isIso_app_of_isColimit_mapCocone` here; `CategoryTheory.NatTrans.isIso_app_of_iso` is `CategoryTheory.NatTrans.stacks_isIso_app_of_iso` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
