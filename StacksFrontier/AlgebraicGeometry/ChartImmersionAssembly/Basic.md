# Assembling immersions from charts covering the source

Module `StacksFrontier.AlgebraicGeometry.ChartImmersionAssembly.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `p : X ⟶ Y` be a morphism of schemes, `U i` opens covering `X` and `W i` opens of `Y` with `U i ≤ p⁻¹(W i)`. Then the range of `p` lies in `⨆ i, W i` (`range_subset_iSup_of_le_preimage`), and `p` is an immersion if every restriction `p ∣_ W i` is (`isImmersion_of_isImmersion_restrict_of_cover`, by `IsZariskiLocalAtTarget.of_range_subset_iSup`). The `W i` need only cover the range of `p`, not `Y`.

`chartOpenOver n S i V` is the `i`-th standard chart `D₊(Tᵢ)` of `ℙⁿ_S` intersected with the preimage of an open `V` of `S`; these opens need not cover `ℙⁿ_S`. Let `s₀, …, sₙ` be global sections of an invertible module `L` on `X` and `p : X ⟶ ℙⁿ_S`. If the restriction of `p` to the nonvanishing open `X_{sᵢ}`, composed with `ℙⁿ_S ⟶ ℙⁿ_ℤ`, is the morphism given by the ratios `sₖ/sᵢ`, then `X_{sᵢ}` lies in the preimage of `D₊(Tᵢ)` (`nvCover_le_preimage_chartOpen`), since the `i`-th ratio is `1`.

The module docstring also announces the assembly theorems over the standard charts and over the charts cut down over the base, and the one-chart case at algebra generators; they are not in this file, and the covering of `ℙⁿ_S` by its standard charts (`iSup_standardOpen_eq_top`) is imported.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ChartImmersionAssembly/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 4 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.ChartImmersionAssembly.awayEval_surjective_of_adjoin`, `Stacks.ChartImmersionAssembly.chartEval_surjective_of_adjoin`, `Stacks.ChartImmersionAssembly.chartImmersion_projCompare_fst`, `Stacks.ChartImmersionAssembly.chartOpen_eq_baseChangeOpen`, `Stacks.ChartImmersionAssembly.isImmersion_chartImmersion_of_adjoin`, `Stacks.ChartImmersionAssembly.isImmersion_chartImmersion_projCompare`, `Stacks.ChartImmersionAssembly.isImmersion_of_isImmersion_chartOverRestrict`, `Stacks.ChartImmersionAssembly.isImmersion_of_isImmersion_chartRestrict`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
