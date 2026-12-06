# Functions on affine fiber-product charts

Module `StacksFrontier.AlgebraicGeometry.Segre.ChartRing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a pullback of affine schemes over an affine base, if a subring of its global functions contains all pullbacks of functions from each factor, it is the whole ring (`Stacks.AlgebraicGeometry.subring_eq_top_of_isPullback`). The global function ring is the tensor product of the two coordinate rings over the base, and pure tensors are products of functions from the two factors.

The same criterion holds on the intersection of the inverse images of two affine opens in a fiber product over an affine base (`subring_eq_top_of_pullback_inf`), with the two maps given by `Scheme.Hom.appLE` and the open given as any `Wo` equal to that intersection. This uses the affine pullback of the two open subschemes and identifies their section maps with the restricted maps on the intersection.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Segre/ChartRing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
