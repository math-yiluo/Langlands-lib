# Generators and the exceptional quotient of a blowup chart

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.ChartPresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For generators `x₁, x₂, x₃` of the maximal ideal `𝔪` of a local ring `A`, consider `B = A[𝔪/x₁]` inside a localization `S` away from `x₁`. `adjoin_range_chartFraction_eq` and `adjoin_range_chartFraction_eq_top` give generation of `B` by the `xᵢ/x₁` over `A`. `aeval_chartFraction_eq_fraction` shows that evaluating a homogeneous `Q` of degree `n` on these fractions gives the fraction `Q(x₁, x₂, x₃)/x₁ⁿ`, comparing both sides after multiplication by the nonzerodivisor `x₁ⁿ`. `fraction_mem_span_singleton_of_mem_pow_succ` puts a fraction `v/x₁ⁿ` in `(x₁)` when `v ∈ 𝔪ⁿ⁺¹`.

`chartExceptionalQuotient` is `B/(x₁)`, and `chartResidue` is the map from the residue field to it, well defined since `𝔪B = (x₁)`. `chartPresentation` is the ring map from `κ[y₂, y₃]` sending `y₂, y₃` to the images of `x₂/x₁, x₃/x₁`. The first ratio is `1`, so `chartPresentation_dehomogenizeFirst` identifies evaluation after dehomogenization with evaluation at the three fractions, and `chartPresentation_dehomogenizeFirst_eq_mk_fraction` gives the class of `Q(x₁, x₂, x₃)/x₁ⁿ` for a homogeneous lift `Q`. `chartPresentation_surjective` follows from generation of the chart, by induction over the adjoined elements.

The module docstring also announces the kernel of the presentation, the converse membership criterion for superficial `x₁` and the identification of the chart quotient with `κ[y₂, y₃]/(q(1, y₂, y₃))`; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/ChartPresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 13 are kept. The 9 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.chartQuotientEquiv`, `AlgebraicGeometry.chartQuotientEquivQuadric`, `AlgebraicGeometry.exists_pow_mul_eq_algebraMap`, `AlgebraicGeometry.exists_pow_mul_eq_algebraMap_of_mem_affineBlowupAlgebra`, `AlgebraicGeometry.ker_chartPresentation`, `AlgebraicGeometry.ker_chartPresentation_eq_span`, `AlgebraicGeometry.ker_chartPresentation_eq_span_singleton`, `AlgebraicGeometry.mem_pow_succ_of_fraction_mem_span_singleton`, `AlgebraicGeometry.mem_pow_succ_of_pow_mul_mem_pow`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
