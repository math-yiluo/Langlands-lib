# Image of the spectrum of an affine open

Module `StacksFrontier.AlgebraicGeometry.FromSpecImageTop`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine open U of a scheme X, `AlgebraicGeometry.IsAffineOpen.fromSpec_image_top` identifies the image of the whole of Spec Γ(U,𝒪_X) under the canonical map to X with U. It uses the equality of the image of the top open with the open range and the range description of the canonical affine map.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FromSpecImageTop.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
