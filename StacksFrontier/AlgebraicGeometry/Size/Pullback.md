# The size of a scheme fiber product

Module `StacksFrontier.AlgebraicGeometry.Size.Pullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any two schemes X and Y over S, the size of X ×_S Y is at most the maximum of the sizes of X and Y, with no bound on the size of S (`Scheme.size_pullback_le`, Stacks 04T6). Around a point of the product, choose basic affine opens in each factor which both map into one affine open of S. Their inverse-image intersection is an affine fiber product (`isAffineOpen_inf_preimage`). Its coordinate ring has bounded cardinality (`Scheme.mk_sections_inf_preimage_le`) because a tensor product is generated additively by finite sums of pure tensors (`Cardinal.mk_tensorProduct_le`).

There are only boundedly many pairs of basic opens from the factors. Refining the resulting affine cover gives a basis of bounded size with bounded section rings. Each affine open has a finite cover by basis members; finite unions bound the number of affine opens (`Scheme.mk_affineOpens_pullback_le`) and restriction injects its section ring into a finite product of the basis section rings (`Scheme.mk_sections_pullback_le`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [04T6](https://stacks.math.columbia.edu/tag/04T6) | `Scheme.size_pullback_le` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Size/Pullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
