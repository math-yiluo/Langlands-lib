# Specializing linear equations on an affine-space fibre

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.AffineSpaceFibreChartConstants`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `x ∈ X`, `Scheme.fromSpecResidueField_appTop_apply` pulls a global function back to its value in `κ(x)`, by passing through the stalk. In the residue fibre chart of `A_X^ι`, `residueFibreChart_appTop_pullback` makes that pullback a constant polynomial. For finite `ι`, `coordForm g` is the global function `∑ i, pr^* (g i) · x_i` on `A_X^ι`, with coefficients pulled back from X, and `residueFibreChart_appTop_coordForm` specializes each `g_i` to its residue at x.

`mem_image_zeroLocus_of_notMem_basicOpen_coordForm` places a point over x where all specified forms vanish in the chart image of the zero locus of the specialized forms. This follows by pulling back each basic open. If the specialized coefficients are the matrix entries of a surjective linear map `ϕ : κ(x)^ι → κ(x)^τ` with finite index sets, `topologicalKrullDim_le_finrank_ker_of_coordForm_vanishing` bounds the topological Krull dimension of any such subset by the κ(x)-dimension of `ker ϕ`, via the affine kernel dimension bound.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/AffineSpaceFibreChartConstants.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
