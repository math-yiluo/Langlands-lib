# Degree of a tensor product on a proper scheme of dimension at most one

Module `StacksFrontier.AlgebraicGeometry.CurveDegreeTensor.Devissage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be proper over a field `k`, and `ℰ`, `𝒱` finite locally free of constant ranks `n` and `m`. For coherent `ℱ` the file proves the identity

`χ((ℰ ⊗ 𝒱) ⊗ ℱ) + nm·χ(ℱ) = m·χ(ℰ ⊗ ℱ) + n·χ(𝒱 ⊗ ℱ)`

and deduces the degree formula. `isCurve_of_topologicalKrullDim_eq_one` records that a proper integral scheme of dimension one over `k` is a curve. `eulerCharacteristic_tensorSheaf_add_of_shortExact_of_isProper` gives additivity of `χ(𝒲 ⊗ −)` along a short exact sequence of coherent modules, for `𝒲` finite locally free of constant rank, using flatness of `𝒲`; its statement also takes coherence of the tensor terms.

The identity is proved on a proper curve in `eulerCharacteristic_tensorSheaf_tensorSheaf_add_of_isCurve`, from the formula `χ(𝒲 ⊗ 𝒢) = r_𝒢·deg(𝒲) + rank(𝒲)·χ(𝒢)`, with `r_𝒢` the rank of `𝒢` at the generic point, and `curveDegree_tensorSheaf_eq_add`, and for a module whose support has dimension at most zero in `eulerCharacteristic_tensorSheaf_tensorSheaf_add_of_supp_le_zero`, where tensoring with a module of rank `r` multiplies `χ` by `r`. For `dim X ≤ 1`, `eulerCharacteristic_tensorSheaf_tensorSheaf_add_of_pushforward` treats a coherent module pushed forward from an integral closed subscheme `Z`: Euler characteristics of the pushforward and of its tensor products are compared with those on `Z` of the pulled-back modules, and `Z` has dimension one, hence is a proper curve, or dimension at most zero. `eulerCharacteristic_tensorSheaf_tensorSheaf_add_of_isCoherent` extends the identity to all coherent `ℱ` by dévissage (zero modules, short exact sequences, and ideal sheaves of integral closed subschemes pushed forward), with coherence witnesses for the tensor terms.

`curveDegree_tensorSheaf_eq_add_of_topologicalKrullDim_le_one` sets `ℱ = 𝒪_X` and subtracts the structure-sheaf contribution to obtain `deg(ℰ ⊗ 𝒱) = m·deg(ℰ) + n·deg(𝒱)`. The final statement needs neither integrality nor a curve structure on `X`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AYX](https://stacks.math.columbia.edu/tag/0AYX) | `curveDegree_tensorSheaf_eq_add_of_topologicalKrullDim_le_one` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 X 4.4 | `eulerCharacteristic_tensorSheaf_tensorSheaf_add_of_isCoherent` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CurveDegreeTensor/Devissage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
