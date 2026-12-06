# The Segre product isomorphism and closed immersion

Module `StacksFrontier.AlgebraicGeometry.SegreProdIso.Main`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `n m : ℕ`, `segreProd` (from another file) is the Segre morphism from the absolute Segre Proj over `ULift ℤ` to the product of the absolute projective spaces `projectiveSpaceAtUniverse n` and `projectiveSpaceAtUniverse m` over the terminal scheme. For each chart index `p = (i, j)`, `segreProdTargetOpen_eq_inf` identifies the product open of the target as the intersection of the inverse images of `D₊(x_i)` and `D₊(y_j)` under the two projections. `isPullback_targetProj` shows that this open is the fibre product of `D₊(x_i)` and `D₊(y_j)` over the whole of the terminal scheme (the legs `baseLeft`, `baseRight`); `isPullback_preimageProj` gives the same square for its inverse image under `segreProd`, by identifying that inverse image with `D₊(x_i y_j)` and using `isPullback_chartProj`.

`chartIsoTargetOpen` is the canonical isomorphism between these two fibre products, and `chartIsoTargetOpen_hom_ι` identifies it with the restriction of `segreProd`, by checking the two projections. Thus `isIso_segreProd_restrict`: `segreProd` restricted to each product open is an isomorphism, and `isIso_segreProd`: `segreProd` is an isomorphism, by the reduction `isIso_segreProd_of_restrict` of another file.

`exists_segreEmbedding`: for every scheme `S` there is a closed immersion `ℙⁿ_S ×_S ℙᵐ_S → ℙ^{nm+n+m}_S` commuting with the structure morphisms to `S`. It is `exists_segreEmbedding_of_isIso_segreProd` (another file) applied to `isIso_segreProd`.

The module docstring also lists the absolute Segre embedding as a main result; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01WD](https://stacks.math.columbia.edu/tag/01WD) | `exists_segreEmbedding` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.3.3 | `exists_segreEmbedding` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SegreProdIso/Main.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 25 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.SegreProdIso.absoluteSegre`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
