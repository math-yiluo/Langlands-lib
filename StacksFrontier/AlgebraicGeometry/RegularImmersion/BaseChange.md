# Base change of quasi-regular immersions

Module `StacksFrontier.AlgebraicGeometry.RegularImmersion.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `i : Z ⟶ X` be an immersion of schemes over `S` with `Z` flat over `S`.

## Main results

- `isQuasiRegularImmersion_baseChange_of_flat`: if `i` is a quasi-regular immersion, so is its base change `pullback.fst (pullback.snd g f) i` along any `g : S' ⟶ S`. It is the `pullback` form of `isQuasiRegularImmersion_of_isPullback`, stated for arbitrary cartesian squares.
- `isRegularImmersion_baseChange_of_isRelativeQuasiRegularImmersion`: if moreover `f : X ⟶ S` is flat and locally of finite presentation and `i` is a relative quasi-regular immersion, the base change is a regular immersion. The base change is again relative quasi-regular over `S'` (flatness of `Z'` over `S'` is `flat_comp_of_isPullback`), so `isRegularImmersion_of_isRelativeQuasiRegularImmersion` applies over `S'`.

## Proof

The canonical open `i.coborderRange` does not commute with base change, so `isQuasiRegularImmersion_of_isPullback` reads quasi-regularity of `i'` through `isQuasiRegularImmersion_baseChange_iff` on the preimage of `i.coborderRange` and reduces to closed immersions: `isQuasiRegularIdealSheaf_definingIdealOfHom_of_isPullback` says that for a closed immersion `j : Z ⟶ Y` over `S` with `Z` flat over `S`, quasi-regularity of `definingIdealOfHom j` passes to the base change `j'`. Its proof is affine-local. Over affine opens a cartesian square gives a pushout square of rings (`isPushout_appLE_of_isPullback_affineOpens`, with `isAffineOpen_inf_preimage_of_isPullback`). `isQuasiRegular_and_isH1Regular_of_isPushout_of_ker_eq_span` carries a quasi-regular generating family of the kernel to the pushout when the quotient is flat over the base (Stacks Tag 0CEP), and `isGeneratedByOn_definingIdealOfHom_of_ker_app_eq_span` (for quasi-compact `j`) turns the kernel computation over an affine open back into generation of the defining ideal sheaf.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [063R](https://stacks.math.columbia.edu/tag/063R) | `isQuasiRegularImmersion_baseChange_of_flat` | quasi_base_change |
| [063U](https://stacks.math.columbia.edu/tag/063U) | `isRegularImmersion_baseChange_of_isRelativeQuasiRegularImmersion` | regularity after arbitrary base change |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 19.2.4 | `isRegularImmersion_baseChange_of_isRelativeQuasiRegularImmersion` | c') => b') |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RegularImmersion/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
