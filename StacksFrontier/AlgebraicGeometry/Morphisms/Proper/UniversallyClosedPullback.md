# Universal closedness on self-fibre-products

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Proper.UniversallyClosedPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a universally closed map between two schemes over the same base, the induced map from the self-fibre-product of the source to that of the target is universally closed (`universallyClosed_map_self_pullback`, the map being `pullback.map` and the hypothesis `p = f ≫ q` saying that f is over the base). The proof is `MorphismProperty.pullbackMap` for universally closed morphisms, which factors the comparison through two base changes of the original map, using stability under base change and composition. The quasi-compactness of this map, announced in the module docstring, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Proper/UniversallyClosedPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.quasiCompact_map_self_pullback`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
