# Dense open immersions and injective structure sheaf maps

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Closure.DenseOpenImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isSchemeTheoreticallyDense_opensRange_iff_mono`: for an open immersion j : U ⟶ X, the image `j.opensRange` is scheme-theoretically dense if and only if the map `j.c` from the structure sheaf of X to the direct image of that of U is a monomorphism. The proof expresses monicity as injectivity on sections, and checks injectivity on the affine-open basis. The section maps for an open immersion are identified with restriction to intersections with its image. The criterion is schematic, not just density of the underlying subset.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01RE](https://stacks.math.columbia.edu/tag/01RE) | `isSchemeTheoreticallyDense_opensRange_iff_mono` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Closure/DenseOpenImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
