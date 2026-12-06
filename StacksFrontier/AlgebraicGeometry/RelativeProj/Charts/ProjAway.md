# Proj of a degreewise localization is an open subscheme

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.Charts.ProjAway`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a graded map from A to B that is a degreewise localization at a degree-zero element g, assume the target irrelevant ideal is contained in the image ideal of the source irrelevant ideal. Then `isOpenImmersion_map` shows that Proj B maps by an open immersion to Proj A, and `opensRange_map` identifies the image with the standard open D₊(g).

On each standard affine chart for an element b of positive degree the map is the spectrum of localization away from g/1 in the homogeneous degree-zero chart ring at b (`basicOpen_ι_comp_map`); that map is an open immersion (`isOpenImmersion_specMap_awayMap`) with image the basic open of g/1 (`range_specMap_awayMap`). These charts cover the target (`iSup_basicOpen_hom_eq_top`) and detect the open immersion property, which is local on the target, and the image.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/Charts/ProjAway.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
