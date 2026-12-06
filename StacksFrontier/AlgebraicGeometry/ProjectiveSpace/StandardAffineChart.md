# Standard affine charts and immersions into projective space

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.StandardAffineChart`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For each homogeneous coordinate of integral projective n-space, `chartIsoBasicOpen` identifies its standard open with the spectrum of a polynomial ring on the other coordinates, with the latter indexed through a chosen equivalence. The chart inclusion `affineChartAtUniverse` is an open immersion. Base change to any scheme S gives the open immersion `affineChart` from affine space over S to projective space over S, compatible with their structure morphisms.

If Y and S are affine and Y → S is locally of finite type, `exists_isImmersion_projectiveSpaceOver_of_isAffine` constructs an immersion into some projective space over S whose composite with the structure morphism to S is Y → S. The closed immersion into affine space supplied by finite algebra generators is composed with an open chart inclusion. The composite need not be closed.

The module docstring also announces that the image of the chart over S is the standard open and that this open is isomorphic to affine n-space over S; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/StandardAffineChart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 12 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
