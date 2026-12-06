# Exactness and direct sums for module-valued cohomology

Module `StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.EilenbergWattsHypotheses`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exact_and_epi_map_rightDerived_of_isZero`: let `F` be an additive functor between abelian categories, with enough injectives in the source, and `S` a short exact sequence `0 → X₁ → X₂ → X₃ → 0`. If `R^{d+1} F(X₁)` vanishes, for the `ℤ`-indexed `rightDerivedPlus`, then `R^d F(X₁) → R^d F(X₂) → R^d F(X₃)` is exact and the map onto `R^d F(X₃)` is epi, for Mathlib's `ℕ`-indexed `rightDerived`. The proof takes the same statement for `rightDerivedPlus`, which comes from the long exact sequence, and transports it along the comparison of the two indexings.

On a quasi-compact quasi-separated scheme, `preservesColimitsOfShape_discrete_rightDerived_moduleGlobalSections`: right derived global sections of module sheaves preserve arbitrary direct sums. Affine opens supply the basis of quasi-compact opens (`hasBasisOfCompactOpens_scheme`), and quasi-separatedness gives quasi-compact intersections (`interCompactOpenIsCompact_scheme`, which restates its hypothesis). The direct-sum theorem for abelian-group-valued cohomology then gives preservation after forgetting the global-section scalar action. The forgetful functor reflects the resulting colimit. The module docstring also announces the restriction of cohomology to quasi-coherent modules, its right exactness, and the hypotheses discharged in a top-degree base-change situation; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/EilenbergWattsHypotheses.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 4 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TopDegreeBaseChange.TopDegreeBaseChangeSituation.preservesColimitsOfShape_discrete_qcohCohomology_X'`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.TopDegreeBaseChangeSituation.preservesFiniteColimits_qcohCohomology_X'`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.additive_qcohCohomology`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.additive_ι_isQuasicoherent`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.preservesColimitsOfShape_discrete_qcohCohomology`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.preservesFiniteColimits_qcohCohomology`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.preservesFiniteColimits_ι_isQuasicoherent`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.preservesFiniteLimits_ι_isQuasicoherent`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.qcohCohomology`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.shortExact_map_ι_isQuasicoherent`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
