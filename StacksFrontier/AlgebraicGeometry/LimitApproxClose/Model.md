# The open model defined by a charted subalgebra

Module `StacksFrontier.AlgebraicGeometry.LimitApproxClose.Model`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For r : Fin n → R, `IsChartedSubalgebra A r` requires a ℤ-subalgebra A ⊆ R to be finitely generated, to contain every r l, and to satisfy `HasAwayNumerators` at each r l. The last condition provides the corresponding localization comparison on the standard open of r l.

Let A be charted by r and f : W ⟶ Spec R an open immersion whose image is exactly the union of the standard opens D_R(r l). Then `IsChartedSubalgebra.isOpenImmersion_comp_SpecMap_val` shows that the composite W ⟶ Spec R ⟶ Spec A is an open immersion, and `IsChartedSubalgebra.opensRange_comp_SpecMap_val` computes its image as the union of the D_A(r l). Each D_R(r l) lifts through f by `chartLift`, and the lift followed by the composite is an open immersion onto D_A(r l). By `IsChartedSubalgebra.preimage_basicOpen`, two points with equal image in Spec A lie in a common chart, which gives injectivity (`IsChartedSubalgebra.injective_comp_SpecMap_val`); the chart open immersions then give the open immersion and its exact image.

The monotonicity of the predicate in A and the packaging of the result as an open model, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxClose/Model.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 16 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.IsChartedSubalgebra.isFiniteTypeOpenModel`, `AlgebraicGeometry.IsChartedSubalgebra.mono`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
