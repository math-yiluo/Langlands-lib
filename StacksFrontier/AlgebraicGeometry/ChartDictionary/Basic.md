# Coordinates on projective charts from generating sections

Module `StacksFrontier.AlgebraicGeometry.ChartDictionary.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `s₀, …, sₙ` be global sections of an invertible module `L` on a scheme `X`, with nonvanishing opens `X_{sᵢ}` and coordinate ratios `ratio s i k = sₖ/sᵢ` on `X_{sᵢ}`. The chart coordinate `Tₖ/Tᵢ` is constructed as a degree-zero fraction of `ℤ[T₀, …, Tₙ]` (`awayCoord`), and transported to a section over `D₊(Tᵢ)` of `ℙⁿ_ℤ` (`chartCoord`), over the `i`-th standard chart of `ℙⁿ_S` (`chartCoordOver`), and over that chart cut down by `pr⁻¹(V)` for an open `V` of `S` (`chartCoordChart`).

At the integral model, `appLE_chartCoord` and `appLE_chartCoord_top` show that the morphism `Y ⟶ ℙⁿ_ℤ` of global functions `s` on a scheme `Y` spanning the unit ideal sends `Tₖ/Tᵢ` to `sₖ · sᵢ⁻¹` on `Y_{sᵢ}`, and to `sₖ` when `sᵢ = 1`; this is the image of a fraction under the map of homogeneous localizations (`basicOpenIsoAway_hom_appLE`). For a morphism `p : X ⟶ ℙⁿ_S` whose restriction to `X_{sᵢ}` is pinned by the ratio family, the chart ring map then sends `Tₖ/Tᵢ` to `sₖ/sᵢ` (`appLE_chartCoordOver`, `appLE_chartCoordChart`), and sends a section of `𝒪_S(V)` to its image under `f : X ⟶ S` when `p` lies over `f` (`appLE_baseSection`).

The `i`-th standard chart of `ℙⁿ_S` is affine over `S`, being a base change of `D₊(Tᵢ) ⟶ Spec ℤ` (`isAffineHom_standardChart_over`), so `D₊(Tᵢ) ⊓ pr⁻¹(V)` is affine for affine `V` (`isAffineOpen_chartOpenOver`). If the ratios and the image of `𝒪_S(V)` generate `Γ(X, X_{sᵢ})` as a ring, the chart ring map is surjective (`surjective_appLE_chartOpenOver`). With `X_{sᵢ}` and `V` affine and `X_{sᵢ} ⊆ f⁻¹(V)`, the restricted morphism `X_{sᵢ} ⟶ D₊(Tᵢ) ⊓ pr⁻¹(V)` is then a closed immersion (`isClosedImmersion_resLE_chartOpenOver`), and `X_{sᵢ} ⟶ ℙⁿ_S` factors through the `i`-th standard chart by an immersion (`exists_isImmersion_standardChart`). `mem_closure_of_adjoin_eq_top` converts generation as an algebra by a subset of the ratios into that generation condition. These are steps of the proof of Tag 01VS.

The module docstring also announces the assembly of these chart immersions into an immersion `p`; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ChartDictionary/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 24 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.ChartDictionary.isImmersion_of_closure`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
