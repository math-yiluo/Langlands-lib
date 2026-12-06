# The nonvanishing open of graded power-map data

Module `StacksFrontier.AlgebraicGeometry.RelativeProjInvertibleMorphism.Locus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : T → S` and a sheaf of graded algebras A on S, `GradedPowerMap` consists of an invertible L on T and module maps `A_n → f_* (L ^⊗ n)` for `n ≥ 0`, multiplicative for sections on each base open. It does not require preservation of the unit. `value` evaluates a homogeneous section a over V as a section of `L ^⊗ n` over `f⁻¹V`, and `value_mul` is the defining product formula there.

`nonvanishingOpenAt` is the nonvanishing open of this value in T, contained in `f⁻¹V`. A `PositiveSection` indexes an affine V and a homogeneous section of degree `d + 1`, `d ≥ 0`. The supremum of the associated opens `openOfPositiveSection` defines `coveringOpen`. Each member lies in it, and `exists_mem_openOfPositiveSection_of_mem_coveringOpen` expresses the converse pointwise by membership in the supremum of opens. The module docstring also announces a membership criterion as an equivalence, the dependence of `coveringOpen` only on the opens of the family, and its description as a union with the matching inclusion criterion; these results are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01O8](https://stacks.math.columbia.edu/tag/01O8) | `value_mul` | item (6): the components of psi are multiplicative across degrees, the value at a product of homogeneous sections over an open of the base being the product of the values in the tensor powers of L over the preimage of that open |
| [01O8](https://stacks.math.columbia.edu/tag/01O8) | `coveringOpen` | the open U(psi) = union over triples (U, V, a) -- V affine open of the base, U = f^{-1}(V), a a homogeneous section of positive degree of A over V -- of the open U_{psi(a)} on which the section psi(a) of L^{tensor deg(a)} over U does not vanish |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjInvertibleMorphism/Locus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 23 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjInvertibleMorphism.GradedPowerMap.coveringOpen_congr`, `Stacks.AlgebraicGeometry.RelativeProjInvertibleMorphism.GradedPowerMap.coveringOpen_eq_iSup`, `Stacks.AlgebraicGeometry.RelativeProjInvertibleMorphism.GradedPowerMap.coveringOpen_le_iff`, `Stacks.AlgebraicGeometry.RelativeProjInvertibleMorphism.GradedPowerMap.mem_coveringOpen_iff`, `Stacks.AlgebraicGeometry.RelativeProjInvertibleMorphism.GradedPowerMap.mem_nonvanishingOpenAt_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
