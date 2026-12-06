# Degree-one chart trivialization and where a pinned map lands

Module `StacksFrontier.AlgebraicGeometry.TwistPullbackChart.Chart`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`degreeOnePullbackTwistIsoUnit`: for a graded ring `𝒞` and p ∈ `𝒞 1`, the pullback of 𝒪(n) to the basic open D₊(p) of Proj is isomorphic to the unit module, for every integer n. It is the ratio trivialization by (p/q)ⁿ in the case q = 1.

`range_subset_chart`: for global functions t₀, …, tₙ on a scheme generating the unit ideal, if tᵢ = 1 then the image of the induced morphism to ℙⁿ_ℤ lies in the standard chart D₊(Tᵢ), since the preimage of D₊(Tᵢ) is the basic open of tᵢ. `range_comp_subset_chart` gives the same for the restriction of a morphism g : X ⟶ ℙⁿ_ℤ to an open V, under the hypothesis `hpin` that this restriction equals the morphism of such a family on V.

The module docstring also announces the factorization through the chart and the trivialization of g*𝒪(1) on each chart; those are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistPullbackChart/Chart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 3 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.TwistPullbackChart.chartFactor`, `Stacks.TwistPullbackChart.chartFactor_fac`, `Stacks.TwistPullbackChart.pullbackTwistRestrictIsoUnit`, `Stacks.TwistPullbackChart.pullbackTwistRestrictIsoUnitChart`, `Stacks.TwistPullbackChart.twistIsoUnitOnChart`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
