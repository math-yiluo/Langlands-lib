# The pinned comparison for the pullback of the projective hyperplane sheaf

Module `StacksFrontier.AlgebraicGeometry.TwistPullbackRatio.Comparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let an invertible module M on X (`Stacks.Ample.IsInvertibleModule`) have global sections s₀, …, sₙ whose nonvanishing opens cover X (`hcov`). Suppose g : X ⟶ ℙⁿ_ℤ restricts on the nonvanishing open of each sᵢ to the morphism of the ratios sₖ/sᵢ (`hpin`). Then `exists_iso_pullback_twistingSheafAtUniverse` gives an isomorphism α : g^*𝒪(1) ⟶ M taking the pullback `pullbackCoordSection g i` of each homogeneous coordinate section Tᵢ (`coordGlobalSection`) to sᵢ.

On the nonvanishing open of sᵢ, both sᵢ and the pulled-back ith coordinate are nonvanishing. Divide by the latter coordinate, then multiply by sᵢ. This gives the chart component `chartApp`, bijective on sections (`bijective_chartApp`). The chart formulas for g identify the pullback of Tⱼ/Tᵢ with sⱼ/sᵢ (`appLE_coordFrac_chart`), so g^*Tⱼ = (sⱼ/sᵢ)·g^*Tᵢ on that open (`resT_pullbackCoordSection`). The two comparisons therefore agree on overlaps and commute with restriction, so they glue to a morphism, which is invertible by its local form. The coordinate formulas also show that it has the required effect on each global section.

Forgetting the identity on coordinate sections gives `nonempty_iso_pullback_twistingSheafAtUniverse`, M ≅ g^*𝒪(1). For a family generating every stalk the nonvanishing opens cover, so `twistPullbackAtUniverse` proves the proposition `Stacks.TwistPullbackChart.TwistPullbackAtUniverse` used for the relative case. The module docstring also lists two existence statements for the bare morphism that are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistPullbackRatio/Comparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 42 declarations of the source file 40 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.TwistPullbackPinned.exists_hom_pullback_twistingSheafAtUniverse`, `Stacks.TwistPullbackPinned.exists_hom_pullback_twistingSheafAtUniverse_of_generatesStalks`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
