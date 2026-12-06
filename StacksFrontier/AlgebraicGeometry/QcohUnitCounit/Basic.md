# The adjunction unit on the pushed-forward structure ring

Module `StacksFrontier.AlgebraicGeometry.QcohUnitCounit.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an arbitrary morphism of schemes f : X → S, in the pullback–pushforward adjunction for modules over f_*𝒪_X and 𝒪_X, `unit_app_unit_comp` computes the composite of the unit on the regular f_*𝒪_X-module with the pushforward of the canonical pullback-to-unit map. The composite is the identity. The latter map is invertible, since the functor of preimages of opens is final, giving `isIso_unit_app_unit`.

For any module G, `isIso_counit_app_pullbackModules` says that invertibility of the unit at G gives invertibility of the counit at its pullback. The triangle identity supplies this implication. These are specific unit/counit facts rather than a claim of equivalence for all modules. The module docstring also announces invertibility of the counit at 𝒪_X and quasi-coherence of f_*𝒪_X over itself for affine f, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QcohUnitCounit/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.QcohUnitCounit.isIso_counit_app_unit`, `Stacks.AlgebraicGeometry.QcohUnitCounit.isQuasicoherent_unit_pushforwardRing`, `Stacks.AlgebraicGeometry.QcohUnitCounit.unitToPushforwardObjUnit_idPushforwardRing`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
