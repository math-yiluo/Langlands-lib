# Composition of twisted inverse images with given adjoints

Module `StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.Composition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let g : Z ⟶ X and f : X ⟶ Y be morphisms whose derived direct images, and that of g ≫ f, preserve quasi-coherent cohomology, at the locally small derived-category models. `quasiCoherentDerivedPushforwardCompIso` restricts the ambient composition isomorphism Rg_* ⋙ Rf_* ≅ R(g ≫ f)_* to these full subcategories, and `quasiCoherentDerivedPushforwardCompIso_hom_app_hom` says it has the same underlying component. If the three restrictions are left adjoints, `twistedInverseImageCompIso` identifies the twisted inverse image of g ≫ f with the composite of those of f and g, in that order, by uniqueness of right adjoints. `quasiCoherentDerivedPushforwardCongr` compares the restricted direct images along equal morphisms.

The module docstring also announces the twisted inverse image of an isomorphism; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/Composition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Duality.quasiCoherentDerivedPushforwardEquivalenceOfIsIso`, `Stacks.Duality.twistedInverseImageCongr`, `Stacks.Duality.twistedInverseImageIsoOfIsIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
