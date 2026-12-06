# Independence of the chosen open for Koszul-regular immersions

Module `StacksFrontier.AlgebraicGeometry.RegularIdealSheaf.Independence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed space `X`, an ideal subsheaf `J` of `O_X` and an open `V`, `restrictSubmodule V J` is `J` restricted to `X|_V`, and `imOpen V W` reads an open of `X|_V` as an open of `X`.

- `notMem_idealQuotientSupport_iff`: a point lies outside the support of `O_X / J` exactly when `J` contains the unit section over some neighbourhood of it. It is proved by computing the stalk of the cokernel of `J ⟶ O_X`. Hence the support is local (`mem_idealQuotientSupport_restrictSubmodule_iff`), and so are generation by sections (`isGeneratedByOn_restrictSubmodule_iff`) and Koszul exactness (`isKoszulSequenceExactOn_restrict_iff`); the latter uses that vanishing of Koszul homology is invariant under a ring isomorphism of stalks, deduced from flat base change for the Koszul complex (Stacks Tag 062H).
- `isKoszulRegularIdealSheaf_restrictSubmodule_iff`: `J|_V` is Koszul-regular exactly when every point of `V` in the support of `O_X / J` has a Koszul-regular generating sequence of `J` on a neighbourhood contained in `V`. Since such sequences restrict to smaller opens (`IsKoszulSequenceExactOn.of_le`), `isKoszulRegularIdealSheaf_restrictSubmodule_congr` gives the same condition for two opens that meet the support in the same points.
- For a morphism of schemes `i` factoring as `j : Z ⟶ V` through an open, `restrictSubmodule_definingIdealOfHom` identifies `restrictSubmodule V (definingIdealOfHom i)` with `definingIdealOfHom j`, and `mem_iff_mem_of_mem_idealQuotientSupport_definingIdealOfHom` shows that two opens in which an immersion is closed meet that support in the same points (both lie in `i.coborderRange`, where the support lies in the image).
- `isKoszulRegularImmersion_iff_of_open`: an immersion `i` is Koszul-regular exactly when `definingIdealOfHom j` is Koszul-regular for any closed immersion `j : Z ⟶ V` with `j ≫ V.ι = i`.
- `isKoszulRegularImmersion_resLE`: if `i` is a Koszul-regular immersion, so is `i.resLE V (i ⁻¹ᵁ V) le_rfl : i ⁻¹ᵁ V ⟶ V` for every open `V`; the canonical open of the restriction is `V ⊓ i.coborderRange` (`imOpen_coborderRange_resLE`).

The module docstring also announces these statements for the H₁-regular and quasi-regular conditions; the file holds them only for Koszul regularity.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [063J](https://stacks.math.columbia.edu/tag/063J) | `isKoszulRegularImmersion_iff_of_open` | part (2): independence of the chosen open |
| [063J](https://stacks.math.columbia.edu/tag/063J) | `isKoszulRegularImmersion_resLE` | part (2): stability under restricting the target to an open |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RegularIdealSheaf/Independence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 62 declarations of the source file 43 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
