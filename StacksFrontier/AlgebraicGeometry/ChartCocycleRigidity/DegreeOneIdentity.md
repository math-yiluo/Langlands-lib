# The nested cocycle for the degree-one twist

Module `StacksFrontier.AlgebraicGeometry.ChartCocycleRigidity.DegreeOneIdentity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a relative Proj chart over an affine open `W`, suppose every point has a nonvanishing degree-one element. The endomorphism of the degree-one twist obtained by undoing the direct restriction comparison and then taking the two comparisons through an intermediate affine chart is the identity (`legEndoChart_eq_id_one`). The section calculation fixes the twists' global sections obtained by restricting homogeneous elements from the largest chart in every natural degree; degree-one rigidity, in the generic form `eq_id_res_legEndo`, turns that calculation into equality of morphisms.

When the nonvanishing hypothesis holds on every affine chart, the pushed-forward comparisons satisfy the nested cocycle law in degree one (`isNestedCocycle_one`). For the symmetric graded algebra of a quasi-coherent module, with the supplied quasi-coherence condition on the graded pieces, the nonvanishing condition is available (`isNestedCocycle_one_sym`), and `symGluedTwistOne` glues the chart twists to `𝒪(1)` on the projective bundle.

The module docstring also announces the same identity at the second reading of the structure sheaf of a projective spectrum; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ChartCocycleRigidity/DegreeOneIdentity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ChartCocycleRigidity.cocycleEndo_eq_id_one`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
