# Nonvanishing of homogeneous sections on the invertible locus

Module `StacksFrontier.AlgebraicGeometry.ProjInvertibleLocus.NonvanishingLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ℕ-graded commutative ring S and natural numbers d and n, an element f ∈ S_{nd} defines a global section of 𝒪(nd) on Proj S. `mem_nonvanishingLocus_degreeSection_iff` says that, at any point x of the invertible locus W_d (`whereInvertible`), this section is nonvanishing at x (its germ is not in 𝔪_x times the stalk) exactly when x ∈ D₊(f). No positivity of d or n is assumed.

For p ∈ S_{e+d}, q ∈ S_e and a point x of D₊(pq), `ratioFiber` is (p/q)ⁿ written as the single fraction p²ⁿ/(pq)ⁿ in the localization at the prime of x; `isUnit_ratioFiber` says it is a unit there. `degreeZeroModuleAt_eq_span_ratioFiber` shows that it spans the degree-zero localization of the shifted module S(nd) over the degree-zero local ring S₍x₎. `degreeSectionRatio` is the coefficient f qⁿ/pⁿ of f/1 in this basis (`mk_eq_degreeSectionRatio_smul_ratioFiber`), and by `degreeSectionRatio_mem_maximalIdeal_iff` it lies in the maximal ideal exactly when f lies in the prime of x. Hence `mk_mem_maximalIdeal_smul_degreeZeroModuleAt_iff`: f/1 lies in 𝔪 times the degree-zero localization exactly when f lies in that prime.

`mem_nonvanishingLocus_degreeSection_iff_of_mem_basicOpen_mul` transports this test to the stalk of 𝒪(nd) along the semilinear stalk identification with the degree-zero localization, which sends the germ of the section to f/1. The pointwise result on W_d follows by writing W_d as the union of the opens D₊(pq) with deg p = deg q + d.

## Watch for

The results are pointwise; the module docstring also announces the equality of subsets X_s ∩ W_d = D₊(f) ∩ W_d and a version on opens with a common-degree cover, which are not in the file.

## References

Stacks Project, Tag 01MV, Tag 01MW, Tag 01MU, Tag 01MP, Tag 01M7 and Tag 01CY.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjInvertibleLocus/NonvanishingLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 14 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjInvertibleLocus.nonvanishingLocus_degreeSection_inter`, `Stacks.AlgebraicGeometry.ProjInvertibleLocus.nonvanishingLocus_degreeSection_inter_of_commonDegreeCover`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
