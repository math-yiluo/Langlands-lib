# Composed twisted inverse image for quasi-compact quasi-separated maps

Module `StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.CompositionExtra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given two composable maps, with derived categories at the locally small models, suppose their derived direct images and that of the composite preserve quasi-coherent cohomology and have right adjoints on the restricted categories. Then `twistedInverseImageCompAdjunction` exhibits the composite of the two twisted inverse images in reverse order as right adjoint to the restricted derived direct image of the composite. It composes the adjunctions and transports the left functor along the direct-image composition isomorphism.

If both maps are quasi-compact and quasi-separated and their targets are quasi-compact, the necessary preservation and adjointness follow from imported results. Then `twistedInverseImageCompIsoOfQcqs` gives the composition isomorphism.

The module docstring also announces the naturality of the composition isomorphism and its identification with the canonical map through the counits; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/CompositionExtra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Duality.twistedInverseImageCompIso_hom_app_eq`, `Stacks.Duality.twistedInverseImageCompIso_obj_hom_naturality`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
