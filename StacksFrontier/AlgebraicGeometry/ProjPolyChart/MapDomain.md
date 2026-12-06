# Change of coefficients on graded polynomial rings and their charts

Module `StacksFrontier.AlgebraicGeometry.ProjPolyChart.MapDomain`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A homomorphism c from a commutative ring R to R′ changes coefficients in the polynomial ring in n + 1 variables, sending homogeneous polynomials of degree d to homogeneous polynomials of degree d. The file shows the resulting Proj map has full domain and describes the change on the degree-zero chart rings.

`coeffGradedHom` is the graded coefficient-change map. `mem_span_X_of_mem_homogeneousSubmodule` shows that every positive-degree homogeneous polynomial lies in the variable ideal, even for an arbitrary variable type, since its monomials have a nonzero exponent. As coefficient change fixes each variable, `irrelevant_le_map_coeffGradedHom` proves the irrelevant-ideal containment required by Mathlib's `Proj.map`. `mapDomain_coeffGradedHom_eq_top` concludes that the library's domain of definition is all of Proj R′[T].

`integralCoeffHom` is the canonical cast from the universe copy `ULift ℤ`, and `integralGradedHom` and `mapDomain_integralGradedHom_eq_top` give its graded extension and full domain. The coefficient rings in the general construction are in the same universe.

`chartBaseChange` is the map between the degree-zero localizations at Tᵢ. By `chartBaseChange_mk`, it acts on coefficients of the numerator and preserves the denominator. `chartBaseChange_chartHom` shows that it is ordinary coefficient change in the affine polynomial coordinates. The proof checks agreement on constants and the coordinate ratios Tⱼ/Tᵢ.

## References

Stacks Project, Tag 01MY and Tag 01NF.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjPolyChart/MapDomain.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
