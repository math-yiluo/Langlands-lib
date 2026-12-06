# The affine-space chart over a residue field

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.AffineSpaceFibreChart`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `x ∈ X`, `residueFibreChart` maps `Spec κ(x)[T_i : i ∈ ι]` into `A_X^ι` via base change along `Spec κ(x) ⟶ X`. It is a preimmersion and hence a topological embedding (`isEmbedding_residueFibreChart`). `residueFibreChart_comp_over` gives its factorization over the residue point, `residueFibreChart_appTop_coord` identifies pullback of coordinates with the variables, and `range_residueFibreChart` identifies the image with the set-theoretic fibre using the cartesian square.

`topologicalKrullDim_le_of_subset_image_zeroLocus` bounds the dimension of any subset in the chart image of `V(I)` by the Krull dimension of the polynomial quotient by I, since the chart is an embedding. For finite index sets and a surjective linear map `ϕ : κ(x)^ι → κ(x)^τ`, `topologicalKrullDim_le_finrank_ker_of_subset_image_zeroLocus` bounds it by `dim ker ϕ` provided the coordinate linear forms of `ϕ` lie in I.

The module docstring also lists a result on coordinates of closed points of affine space over an algebraically closed field; the file does not contain it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/AffineSpaceFibreChart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.AffineSpace.exists_coords_of_isClosed_singleton`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
