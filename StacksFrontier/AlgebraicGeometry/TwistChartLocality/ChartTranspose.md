# The adjoint transpose on a standard twist chart

Module `StacksFrontier.AlgebraicGeometry.TwistChartLocality.ChartTranspose`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let ψ : 𝒜 →+*ᵍ ℬ be a map of graded rings with ℬ₊ ≤ ψ(𝒜₊), and f ∈ 𝒜 d with d > 0. The chart morphisms `Proj.awayι 𝒜 f` and `Proj.awayι ℬ (ψ f)` and Spec of the chart ring map `Away.map ψ f` form a commutative square with `Proj.map ψ hψ`.

`chartPushforwardTwistMap` is the explicit comparison `pushforwardTwistMap` followed by the unit of the chart adjunction of Proj ℬ and the comparisons of direct images along the two factorizations of the square. `chartAdjointTwistMap` is its transpose along the chart of Proj 𝒜, a morphism from the chart inverse image of 𝒪_{Proj 𝒜}(n) to the direct image along Spec(`Away.map ψ f`) of the chart inverse image of 𝒪_{Proj ℬ}(n).

`pullback_awayι_map_twistMap_eq`: the inverse image of the comparison map `twistMap ψ hψ n` along `Proj.awayι ℬ (ψ f)` equals the `transpose` of `chartAdjointTwistMap` along Spec(`Away.map ψ f`), preceded by three canonical isomorphisms between inverse images. The proof is a sequence of changes of adjunction through the two factorizations of the square. `isIso_pullback_awayι_map_twistMap_iff`: hence the chart inverse image of the comparison is an isomorphism if and only if that transpose is. The file does not prove that the transpose is invertible.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistChartLocality/ChartTranspose.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
