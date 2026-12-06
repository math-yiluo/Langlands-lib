# Affine overlap charts cut out by products

Module `StacksFrontier.AlgebraicGeometry.VeryAmpleAffineBase.OverlapChart`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ℕ-graded commutative ring, `basicOpen_mul_le_left` and `basicOpen_mul_le_right` put D₊(yf) inside D₊(y) and D₊(f), respectively, by divisibility. `basicOpen_mul_le_coborderRange` therefore carries containment in the coborder of an immersion's image from D₊(f) to D₊(yf).

For an immersion `α : X ⟶ Proj A`, `isAffineOpen_preimage_basicOpen_mul` assumes y ∈ A₁, f ∈ A_d, and D₊(f) in the coborder of the range. It gives affineness of α⁻¹(D₊(yf)) using that containment and the strictly positive homogeneous degree 1 + d of yf.

The module docstring also announces the identification of the overlap with the chart of the product, the closed immersion and the sections over the overlap chart, and affineness of the overlap written as a nonvanishing locus; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/VeryAmpleAffineBase/OverlapChart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 4 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.OverlapChart.isAffineOpen_basicOpen_appLE_mul`, `Stacks.OverlapChart.isClosedImmersion_restrict_basicOpen_mul`, `Stacks.OverlapChart.preimage_basicOpen_inf_mul`, `Stacks.OverlapChart.surjective_awayToChart_mul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
