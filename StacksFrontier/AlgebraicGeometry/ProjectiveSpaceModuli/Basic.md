# Generating tuples and chartwise uniqueness in projective space

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a scheme and `n ≥ 0`. In `Stacks.ProjectiveSpaceModuli`, a `GeneratingTuple` is an invertible `𝒪_X`-module L and an ordered family `(s₀, …, s_n)` of global sections generating L at every stalk. `Points` is the quotient by `Isomorphic`: an isomorphism of modules must carry each `s_i` to the section of the same index. `tautological` attaches to `g : X → ℙⁿ_ℤ` the pullback of `𝒪(1)` and of its coordinate sections `T_i`; `pointsOfHom` takes its class. `nvOpen_pullbackCoordSection` identifies each coordinate's nonvanishing open with `g⁻¹D₊(T_i)`, and these opens cover, giving `taut_generates`.

`IsPinned` means that on `X_(s_i)` the morphism is the chart morphism defined by the ratios `s_j/s_i`. For the tautological tuple, `resT_pullbackCoordSection_of_le` identifies the pullback of `T_j/T_i` as the multiplier carrying `g^*T_i` to `g^*T_j` on every open inside `g⁻¹D₊(T_i)`. These fractions determine maps out of the degree-zero localization by `away_ringHom_ext_coordFrac`: homogeneous monomial fractions are products of the coordinate fractions, and maps agree on integral coefficients. Affineness of `D₊(T_i)` then proves `taut_pin`. Isomorphisms matching the sections preserve the opens and ratios (`pin_of_iso`), and agreement on the covering opens proves `eq_of_isPinned` and `pointsOfHom_injective`. For a given pinned morphism, `isomorphic_tautological_of_isPinned` identifies its tautological tuple with the pinning tuple by comparing the pullback twist and sections on these opens.

`pullbackTuple` pulls back both the module and the sections, preserving generation by pullback of the nonvanishing cover, and induces `pullbackPoints`. For `h : Y → X`, `pointsOfHom_comp` identifies the class for `g ∘ h` with the pullback of the class for g by the pullback-composition isomorphism on modules and its compatibility with sections. The recovery theorem assumes a pinned morphism. The module docstring announces that `ℙⁿ_ℤ` represents the functor, that is, a bijection between morphisms and classes of tuples; the file proves only injectivity of the classifying map and its naturality, not surjectivity.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01NE](https://stacks.math.columbia.edu/tag/01NE) | `pointsOfHom_comp` | naturality of the bijection in the test scheme |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceModuli/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 52 declarations of the source file 46 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveSpaceModuli.bijective_pointsOfHom`, `Stacks.ProjectiveSpaceModuli.moduleIso_hom_inv_app`, `Stacks.ProjectiveSpaceModuli.pointsEquiv`, `Stacks.ProjectiveSpaceModuli.pointsEquiv_apply`, `Stacks.ProjectiveSpaceModuli.pointsEquiv_symm_eq`, `Stacks.ProjectiveSpaceModuli.pointsOfHom_surjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
