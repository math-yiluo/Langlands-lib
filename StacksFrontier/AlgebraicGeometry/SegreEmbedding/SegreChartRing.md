# The standard chart ring of the Segre product

Module `StacksFrontier.AlgebraicGeometry.SegreEmbedding.SegreChartRing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring, `X`, `Y` index types with decidable equality, and the Segre grading a `GradedAlgebra` instance hypothesis. The degree-zero homogeneous localization of the Segre ring at `xᵢyⱼ` is isomorphic (`segreChartIso`) to the polynomial ring on the indices `k ≠ i` and `ℓ ≠ j`. The forward map `fromAwayS` extends `segreDehom`, the restriction of `dehomAmbient` (substitute one for `xᵢ` and `yⱼ`), which sends `xᵢyⱼ` to a unit. The inverse `toAwayS` sends the left chart variable at `k` to `(xₖyⱼ)/(xᵢyⱼ)` and the right one at `ℓ` to `(xᵢyₗ)/(xᵢyⱼ)` (`genSubQuot`).

One composite (`fromAwayS_comp_toAwayS`) is checked on constants and chart variables. For the other, an element of Segre degree d has total degree `d + d` (`isHomogeneous_of_mem_gradePiece`), and the substitution `xₖ ↦ xₖyⱼ`, `yₗ ↦ xᵢyₗ` (`shiftHom`) multiplies it by `(xᵢyⱼ)ᵈ` (`shiftHom_of_mem_grading`, by the weighted scaling identity applied once for each of the two weights). With the total-degree scaling identity this shows that the dehomogenization of `a` maps back to `a / (xᵢyⱼ)ᵈ` (`val_toAwayS_segreDehom`), whence `toAwayS_fromAwayS`. The isomorphism `segreChartTensorIso` then writes the target as the tensor product over `R` of the two polynomial rings on the remaining indices, through `MvPolynomial.tensorEquivSum`. Nothing in the file is geometric.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SegreEmbedding/SegreChartRing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
