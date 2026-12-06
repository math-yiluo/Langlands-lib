# Stability and localization of relative global complete intersections

Module `StacksFrontier.RingTheory.CompleteIntersection.Relative`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.StacksIsRelativeGlobalCompleteIntersection.baseChange_and_localization_away_and_localization_base` preserves relative global complete intersections under three operations: base change along any pushout square `Algebra.IsPushout R S R' S'` (nothing assumed about `R → R'`), localization `S'` of `S` away from any `g ∈ S`, and replacement of the base by a localization `Rₘ` of `R` at a submonoid through which `R → S` factors. After base change the fibre over a prime `p'` of `R'` is the base change of the fibre over `p' ∩ R` along a residue field extension, which preserves dimension. Principal localization localizes the fibres and preserves dimension for nonzero localizations. Localizing the base in the given factorization is a pushout. `Algebra.StacksIsRelativeGlobalCompleteIntersection.baseChange` is the first part alone. `Algebra.StacksIsRelativeGlobalCompleteIntersection.of_algEquiv` transfers the property along an `R`-algebra isomorphism, and `Algebra.StacksIsRelativeGlobalCompleteIntersection.of_presentation` obtains it from a presentation with finitely many variables and relations that is a relative global complete intersection.

`Algebra.Presentation.localizationAwayComp` adjoins a variable `T` and the relation `hT − 1` to a presentation of `S`, presenting the localization at the image `g` of `h`. `Algebra.Presentation.natCard_le_ringKrullDim_add_natCard`: a nonzero algebra presented over a field by `n` variables and `c` relations has `n ≤ dim A + c`. With it, `Algebra.Presentation.isRelativeGlobalCompleteIntersection_localizationAwayComp` shows that if `c ≤ n` and every fibre of `Spec(S_g) → Spec(R)` has dimension at most `n − c`, this presentation of `S_g` is a relative global complete intersection. `Algebra.Presentation.exists_notMem_isRelativeGlobalCompleteIntersection` assumes `dim_q(S/R) + c = n` at a prime `q` of `S` and finds such an `h` with `g ∉ q`, the upper bound coming from semicontinuity of fibre dimension. `Algebra.Presentation.localizationAwayCompOfMulMem` allows replacement relations in the kernel whose span contains every original relation multiplied by `h`.

The module docstring also announces stability of the specific presentations (Tag 00SS) and existence statements over `V(I)` and over a prime of `R`; these are not in the file.

Reference: Stacks Tag [00ST](https://stacks.math.columbia.edu/tag/00ST), part (3).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00ST](https://stacks.math.columbia.edu/tag/00ST) | `Algebra.Presentation.exists_notMem_isRelativeGlobalCompleteIntersection` | (3): the presentation of `S_g` is `Algebra.Presentation.localizationAwayComp`, the source's `R[x_1, …, x_n, x_{n+1}]/(f_1, …, f_c, h x_{n+1} - 1)`, and `dim_𝔮(S/R) = n - c` is `Algebra.relativeDimensionAt R 𝔮 + c = n` (tag 00QD), written additively as in Definition 00SP. The numbers of variables and relations are `Nat.card ι` and `Nat.card σ`. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/CompleteIntersection/Relative.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 42 declarations of the source file 25 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `Algebra.IsRelativeGlobalCompleteIntersection.baseChange` is `Algebra.StacksIsRelativeGlobalCompleteIntersection.baseChange` here; `Algebra.IsRelativeGlobalCompleteIntersection.baseChange_and_localization_away_and_localization_base` is `Algebra.StacksIsRelativeGlobalCompleteIntersection.baseChange_and_localization_away_and_localization_base` here; `Algebra.IsRelativeGlobalCompleteIntersection.of_algEquiv` is `Algebra.StacksIsRelativeGlobalCompleteIntersection.of_algEquiv` here; `Algebra.IsRelativeGlobalCompleteIntersection.of_presentation` is `Algebra.StacksIsRelativeGlobalCompleteIntersection.of_presentation` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
