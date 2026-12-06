# Counit of affine pushforward on quasi-coherent modules

Module `StacksFrontier.AlgebraicGeometry.PushforwardColimits.Counit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine morphism `f : X ⟶ S`, the adjunction considered (`pullbackPushforwardAdjunction f`, the adjunction of Stacks Tag 01SB) has as left adjoint the extension from modules over `f_*𝒪_X` back to `𝒪_X`-modules, and as right adjoint the direct image keeping its `f_*𝒪_X`-module structure. `isIso_counit_app_of_isQuasicoherent` proves its counit invertible at every quasi-coherent `𝒪_X`-module. Invertibility is checked on affine opens `V` of `S`; their preimages are affine, so the restricted quasi-coherent module has a global presentation, and the counit theorem for presented modules applies over `V`. This is the counit half only; invertibility of the unit at arbitrary quasi-coherent `f_*𝒪_X`-modules is not proved in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PushforwardColimits/Counit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
