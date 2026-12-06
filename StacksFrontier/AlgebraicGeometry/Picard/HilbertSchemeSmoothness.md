# Relative dimension of a smooth morphism from its local fibre dimensions

Module `StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeSmoothness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X → S` be smooth. If at every `x ∈ X` the local topological Krull dimension of the fibre over `f(x)` at the corresponding fibre point equals `n ∈ ℕ`, `smoothOfRelativeDimension_of_fiberDimensionAt_eq` proves that f is smooth of relative dimension n.

For each x, choose affine standard smooth charts of source and target with a presentation by variables and relations. The relative global complete-intersection formula gives local fibre dimension as their number difference, and the open-chart comparison identifies it with the dimension in the original fibre. Thus the presentation has relative dimension n, providing the required chart around x. The hypothesis concerns the local dimension at every fibre point, not just the dimension of each fibre as a whole. The module docstring announces the smoothness of the Hilbert schemes of points on a smooth relative curve (Tag 0B9H) and results on degree-zero families and point addition, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Picard/HilbertSchemeSmoothness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 1 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
