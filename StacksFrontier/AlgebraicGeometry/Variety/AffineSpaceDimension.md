# Dimension of affine space and non-dense images

Module `StacksFrontier.AlgebraicGeometry.Variety.AffineSpaceDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Statements

For a field k and finite index set I, `AlgebraicGeometry.topologicalKrullDim_affineSpace_of_finite` gives `dim A_k^I = #I`. In any space, a subset whose closure has dimension strictly smaller than the ambient space is not dense (`not_dense_of_topologicalKrullDim_closure_lt`), or equivalently has proper closure (`closure_ne_univ_of_topologicalKrullDim_closure_lt`).

Let X be Noetherian as a space, locally of finite type over k, with `dim X < #I`. A k-morphism `X → A_k^I` has image contained in a proper closed subset (`AlgebraicGeometry.AffineSpace.closure_range_ne_univ_of_topologicalKrullDim_lt`).

The module docstring also announces the corresponding statement for the image of a closed subset of X, and a version for the index set `Fin r`; these are not in the file.

## Proof

Identify affine space with the spectrum of the polynomial ring and use its Krull dimension formula over a field. The dimension of the image closure is bounded by `dim X`; equality of the closure with the entire affine space would contradict the strict dimension bound.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/AffineSpaceDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.AffineSpace.closure_image_ne_univ_of_topologicalKrullDim_lt`, `AlgebraicGeometry.topologicalKrullDim_affineSpace_fin`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
