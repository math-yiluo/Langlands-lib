# Comparing twist sections with localized fractions

Module `StacksFrontier.AlgebraicGeometry.TwistChartLocality.ComparisonSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let ψ : 𝒜 →+*ᵍ ℬ be a map of graded rings with ℬ₊ ≤ ψ(𝒜₊), inducing `Proj.map ψ hψ`, and f ∈ A.

`fibreMap_moduleToFiber_comparison`: for a point y of Proj ℬ over D₊(f) with y ∈ D₊(ψ f) and any w ∈ A[1/f], sending w to the fibre at the image of y and then applying the fibre comparison `fibreMap` agrees with applying `awayModuleMap` (ψ on numerator and denominator) and then sending to the fibre at y. The identity holds on the whole localized module, with no degree condition; it is proved on fractions.

`sectionsMap_degreeZeroToSection_val`: for every element v of the degree-zero localization 𝒜(n)₍f₎, the comparison on sections `sectionsMap` over D₊(f) carries the section attached to v to the section attached to `twistDegreeZeroMap v`, pointwise at such y. It is the previous identity applied to v. Neither statement asserts that a map is an isomorphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistChartLocality/ComparisonSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
