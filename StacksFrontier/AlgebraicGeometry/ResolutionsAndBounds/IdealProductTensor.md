# Local pure-tensor presentations on affine opens

Module `StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealProductTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `𝒪_X`-modules `A, B`, `Stacks.AlgebraicGeometry.IdealProduct.tensorModules` denotes their sheaf tensor product as a scheme module. For an open W, any section of this tensor product over W restricts near each point of W to a finite sum of pure tensors on an affine open `V ⊆ W` (`exists_affineOpen_sum_toTensorSheafSection`). Use local representability by finite sums on a covering sieve and refine an open through the point to an affine one. No quasi-coherence assumption is made on the factors.

The module docstring describes multiplication of sections of powers of ideal sheaves and the epimorphism `Kⁿ ⊗ K'ⁿ ⟶ (K K')ⁿ`; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/IdealProductTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 2 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
