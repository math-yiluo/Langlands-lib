# Projections from a limit and a good diagram

Module `StacksFrontier.AlgebraicGeometry.LimitMorphismAt.Situation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an inverse system of Noetherian schemes with affine transition maps, indexed by a nonempty directed preorder, let D be the `AlgebraicGeometry.LimitNoetherianSituation` with limit S. `stage` and `proj` denote the stage Sᵢ and the limit projection S ⟶ Sᵢ. If G is a good diagram over f : X ⟶ S with stage model W ⟶ Sᵢ, `GoodDiagram.induced_fst` and `GoodDiagram.induced_snd` identify the two projections of its induced map from X to the fibre product of S and W over Sᵢ with f and with the given map X ⟶ W. These are the two pullback-lift equations. The local finite type, quasi-compactness and closed-immersion fields of a good diagram are made instances. The index universe is independent of the scheme universe.

References are Tag 0CNM and Tag 0CNP.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitMorphismAt/Situation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
