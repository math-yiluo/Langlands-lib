# Laurent model of ordered Čech cochains

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.OrderedCechMonomialModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For 𝒪(d) on ℙⁿ_R = Proj R[T₀, …, Tₙ], the intersection of the standard opens selected by a tuple of distinct indices with set of values s is D₊(∏_{i ∈ s} Tᵢ), by `inter_eq_basicOpen_chartDenom`. For such a tuple, `interChartAddEquiv` identifies its sections with the Laurent chart for s. `coe_ordInterChartAddEquiv_restr` expresses restriction to a smaller open as inclusion of Laurent coefficient families when the set of inverted variables increases.

`twistOrdCochainEquiv` combines these chart equivalences with reindexing by increasing tuples to identify the ordered Čech cochains with the Laurent model. `twistOrdCochainEquiv_ordD` intertwines the differentials: each restriction term preserves the Laurent coefficients, and deleting position j contributes the sign (−1)ʲ. These comparisons are isomorphisms of additive groups; the file does not show them to be linear over the coefficient ring. The module docstring also lists a formula for the value of `twistOrdCochainEquiv` at a set of indices, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/OrderedCechMonomialModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 19 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveSpace.Cohomology.coe_twistOrdCochainEquiv_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
