# The formal glueing complex

Module `StacksFrontier.RingTheory.Localization.Glueing.FormalGlueingComplex.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative R-algebra S, an R-module M, and a finite family fᵢ in R, the file constructs the glueing complex comparing scalar extension to S with localization at the fᵢ.

`FormalGlueing.GlueingTerm f N p` is the product Cᵖ(N) of localizations of N at the products of fᵢ over p-element subsets of the index set. `FormalGlueing.glueingDifferential` is the alternating sum of restrictions from subsets to larger subsets.

The complex has terms M, (M ⊗_R S) × C¹(M), and C¹(M ⊗_R S) × C²(M), in that order. `FormalGlueing.glueingAlpha` sends m to the tensor m ⊗ 1 and the tuple of fractions m/1. For an input (y, (mᵢ)), `FormalGlueing.glueingBeta` takes the differences y/1 − mᵢ ⊗ 1 on the localized scalar extensions and the differences mᵢ − mⱼ on pairwise overlaps, with i < j.

`FormalGlueing.glueingBeta_comp_glueingAlpha` proves the composite is zero. The tensor and localization maps agree on the common image of m, and the two opposite Čech signs cancel on a pair.

The pairwise component of beta uses the negative of the Čech differential. The zero-composite theorem applies to arbitrary S and supplies the complex used for the exactness results in the companion files.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05EJ](https://stacks.math.columbia.edu/tag/05EJ) | `glueingBeta_comp_glueingAlpha` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingComplex/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
