# Unit and counit of affine pushforward on presented modules

Module `StacksFrontier.AlgebraicGeometry.PushforwardColimits.Unit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine morphism `f : X ⟶ S`, consider the adjunction `pullbackPushforwardAdjunction f` between `f_*𝒪_X`-modules and `𝒪_X`-modules: extension back to `𝒪_X`-modules, left adjoint to the direct image keeping its `f_*𝒪_X`-module structure. `isQuasicoherent_pullbackModules_unit` shows that the left adjoint carries `f_*𝒪_X` itself to a quasi-coherent module (the structure sheaf). `isIso_unit_app_free` makes the unit invertible at the free `f_*𝒪_X`-module on any type, by writing it as a coproduct of copies of `f_*𝒪_X`, at which the unit is already known to be invertible; the left adjoint preserves the coproduct, and so does the affine direct image, its terms being quasi-coherent. `isIso_counit_app_free` follows at free `𝒪_X`-modules, since the left adjoint carries free modules to free modules and the counit is invertible at the image of a module where the unit is.

`isIso_unit_app_of_presentation` and `isIso_counit_app_of_presentation` extend the conclusions to modules with explicit free presentations, using the coequalizer of the relation map and zero. The adjunction functors preserve the colimits involved on the free terms, and `isIso_app_of_isColimit` makes a natural transformation invertible on the colimit when it is invertible on the terms and both functors preserve that colimit. The presentation is given; it need not have finitely many generators or relations.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PushforwardColimits/Unit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
