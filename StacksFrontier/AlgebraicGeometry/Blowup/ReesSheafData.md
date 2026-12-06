# Gluing the affine Rees projective spectra

Module `StacksFrontier.AlgebraicGeometry.Blowup.ReesSheafData`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme with ideal-sheaf data `I`, take over each affine open `U` the projective spectrum of the Rees algebra of `I(U)`. Its degree-zero ring is the ring of functions on `U` (`reesBase`), and restriction between affine opens acts coefficientwise (`reesRestrict`). The restriction arises from flat base change of the Rees algebra; the map on projective spectra is an open immersion (`isOpenImmersion_proj_map_reesRestrict`) with image the inverse image of the smaller affine open (`opensRange_proj_map_reesRestrict`). Degree-zero identifications commute with these maps (`reesBase_restrict`).

These data, collected in `reesData`, glue to a relative Proj `blowUp` over the base, with structure morphism `blowUpToBase` and charts `blowUpChart`. The restriction of the blowup morphism over each affine open is the corresponding Rees projective spectrum, by a pullback square (`isPullback_blowUpChart`). The exceptional ideal `exceptionalIdeal` is defined as the inverse image ideal; the closed subscheme it cuts out, which the module docstring also announces, is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01NO](https://stacks.math.columbia.edu/tag/01NO) | `isOpenImmersion_proj_map_reesRestrict` | open immersion, for the Rees algebra of a quasi-coherent ideal sheaf |
| [01NO](https://stacks.math.columbia.edu/tag/01NO) | `opensRange_proj_map_reesRestrict` | image is the preimage, for the Rees algebra of a quasi-coherent ideal sheaf |
| [01OG](https://stacks.math.columbia.edu/tag/01OG) | `blowUp` | the blowup as a scheme |
| [01OG](https://stacks.math.columbia.edu/tag/01OG) | `blowUpToBase` | the blowup morphism |
| [01OG](https://stacks.math.columbia.edu/tag/01OG) | `isPullback_blowUpChart` | the affine charts of the blowup |
| [0804](https://stacks.math.columbia.edu/tag/0804) | `isPullback_blowUpChart` | the canonical identification of b⁻¹(U) with Proj of the Rees algebra |
| [01OG](https://stacks.math.columbia.edu/tag/01OG) | `exceptionalIdeal` | the exceptional ideal sheaf |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 8.1.3 | `blowUp` |  |
| EGA | IV 19.4.1 | `blowUp` |  |
| SGA | 6 VII 1.8 | `blowUp` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ReesSheafData.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 19 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Blowup.exceptionalDivisor`, `Stacks.Blowup.iSup_opensRange_blowUpChart`, `Stacks.Blowup.instCanonicallyOverBlowUp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
