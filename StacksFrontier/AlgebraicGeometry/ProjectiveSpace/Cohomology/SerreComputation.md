# Serre's calculation of twist cohomology on projective space

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.SerreComputation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For n = m + 1 > 0, a commutative ring R and an integer d, `serreTwistCohomology` packages

`H⁰(ℙⁿ_R, 𝒪(d)) ≅ P_d`,  `Hⁿ(ℙⁿ_R, 𝒪(d)) ≅ Hom_R(P_{−n−1−d}, R)`,

as isomorphisms of R-modules, with all other degrees zero. Here ℙⁿ_R = Proj P with P = R[T₀, …, Tₙ], the cohomology `twistCohomology` is an R-module through the coefficient pullback `coeffScalar`, and P_e is the polynomial chart with no variable inverted, which is zero for negative e. The package also gives the two nonzero rows with homogeneous polynomials when the indicated degree is nonnegative.

`twistCohomologyIsoOrderedHomology` uses the affine standard cover and its affine intersections to compare sheaf cohomology with ordered Čech cohomology. `twistOrderedComplexIsoLaurent` upgrades the chart identifications to an isomorphism of complexes of R-modules between the ordered Čech complex and the Laurent complex. The resulting `twistCohomologyIsoLaurentHomology` transports the degree-zero, top-degree and vanishing calculations of the Laurent complex. The comparison applies in all dimensions, but the three-row package separates the endpoints only for n > 0.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01XU](https://stacks.math.columbia.edu/tag/01XU) | `serreTwistCohomology` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 2.1.13 | `serreTwistCohomology` | more general |
| SGA | 7 XIX 1.2 | `serreTwistCohomology` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/SerreComputation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
