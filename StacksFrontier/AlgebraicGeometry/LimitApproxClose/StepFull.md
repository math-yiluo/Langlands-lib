# Extending an approximation by one affine open

Module `StacksFrontier.AlgebraicGeometry.LimitApproxClose.StepFull`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S be quasi-separated, V a quasi-compact open and Y an affine open with V ⊔ Y = ⊤. Suppose V is the vertex of a limiting cone over a diagram D on the order dual of a nonempty directed preorder, with affine transitions and stages locally of finite type and quasi-compact over the terminal scheme. `exists_finiteTypeApproximation_of_sup_affine` gives an approximation of S relative to this cone on V, in the sense of `Scheme.FiniteTypeApproximation`, whose index maps cofinally to the original one.

After passing to the stages above one stage, the overlap V ⊓ Y is cut out by compatible quasi-compact opens of the stages. A finite family of sections of Y whose standard opens cover the overlap lifts, at one later stage k₁, to sections of the overlap model whose standard opens are affine and cover it. `exists_approximation_of_lateStage` takes such a family at the single stage k₁, together with the compatible opens, quasi-separated stages and the limiting cones over the stages and over the overlap models, and restricts to the stages above k₁. There `laterFam` pushes the family along the transitions; `basicOpen_laterFam`, `isAffineOpen_basicOpen_laterFam` and `iSup_basicOpen_laterFam_eq_top` show that its standard opens are inverse images of the original ones, hence affine and covering; `tau_laterFam` and `map_laterFam` show that it still lifts the sections of Y and is compatible with the transitions. `isLimit_laterCw` restricts the limiting cone over the overlap models, and `isColimit_Γ_mapCocone_laterCw` (Tag 01Z0) makes the sections of the overlap the colimit of the sections of the restricted models. These are the inputs of `Stacks.GluedStep.exists_approximation`, and composing the cofinal index maps returns an approximation over the original diagram. The definitions `laterW`, `laterMdl`, `laterPv` and `laterT` carry the data to the restricted stages. All preorders and schemes share one universe.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxClose/StepFull.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
