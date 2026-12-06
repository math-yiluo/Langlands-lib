# Composition of derived direct images

Module `StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For composable morphisms f : X ⟶ Y and g : Y ⟶ Z of schemes, at the locally small derived-category models, `derivedPushforwardCompIso` identifies the composite Rf_* ⋙ Rg_* of the two unbounded derived direct images with R(f ≫ g)_*. Both functors are right adjoints of L(f ≫ g)^*: the composite through the two derived adjunctions, read along the composition isomorphism for derived pullback. The isomorphism is the uniqueness isomorphism of right adjoints. No flatness or properness assumption is needed.

The module docstring also announces the comparison of derived direct images around a commutative square, the transformation underlying Tag 0A9K and the base change map of Tag 0AA6; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Duality.derivedPushforwardSquareIso`, `Stacks.Duality.quasiCoherentDerivedPushforwardSquareIso`, `Stacks.Duality.twistedInverseImageBaseChangeMap`, `Stacks.Duality.twistedInverseImagePushforwardBaseChange`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
