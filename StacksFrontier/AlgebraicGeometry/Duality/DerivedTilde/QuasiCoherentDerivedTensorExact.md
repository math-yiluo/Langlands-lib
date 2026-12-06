# Exactness and coproducts of right tensoring

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.QuasiCoherentDerivedTensorExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For M ∈ D_QCoh(X) on a scheme X, the endofunctor K ↦ K ⊗ᴸ M commutes with the integer shift (`commShift_quasiCoherentDerivedTensorFlipObj`), preserves distinguished triangles (`isTriangulated_quasiCoherentDerivedTensorFlipObj`), and preserves coproducts indexed in the universe of X (`preservesColimitsOfShape_quasiCoherentDerivedTensorFlipObj`), in `Stacks.Duality`. The comparison `quasiCoherentDerivedTensorFlipObjCompιIso` identifies composition with the inclusion with ambient right tensoring. The ambient tensor is triangulated and preserves these coproducts, the latter by symmetry and coproduct preservation of left tensoring. The fully faithful inclusion transfers the properties. The same instances are expressed for `tensorRight M` in the monoidal structure on D_QCoh(X).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/QuasiCoherentDerivedTensorExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
