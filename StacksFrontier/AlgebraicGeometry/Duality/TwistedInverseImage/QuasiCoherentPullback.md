# Restricting derived pullback and its adjunction

Module `StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.QuasiCoherentPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes f : X ⟶ Y, `derivedPullback` is the unbounded derived pullback Lf^* : D(𝒪_Y) ⥤ D(𝒪_X), the ringed-space derived pullback of the underlying morphism, and `derivedAdjunction` is the adjunction Lf^* ⊣ Rf_* on the unbounded derived categories, for any f. The derived categories are the locally small models, set as local instances.

Given `hpull`, that Lf^* sends complexes with quasi-coherent cohomology to such complexes, `quasiCoherentDerivedPullback` restricts Lf^* to the full subcategories D_QCoh, compatibly with the inclusions (`quasiCoherentDerivedPullbackCompιIso`). Given also `hpush`, the same property of Rf_*, `quasiCoherentDerivedAdjunction` restricts the adjunction along the fully faithful inclusions, and `commShift_quasiCoherentDerivedPullback` makes the restricted Lf^* commute with shifts as the left adjoint of the restricted Rf_*. The shift structure thus needs both hypotheses.

The module docstring's result on Tag 0A9E is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/QuasiCoherentPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Duality.DerivedPushforward.isLeftAdjoint_quasiCoherentDerivedPushforward_of_compactDerivedPullback`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
