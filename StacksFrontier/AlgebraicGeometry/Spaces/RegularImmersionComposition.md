# Composition of Koszul-regular immersions of schemes

Module `StacksFrontier.AlgebraicGeometry.Spaces.RegularImmersionComposition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The composite of two Koszul-regular immersions of schemes is Koszul-regular (`Stacks.AlgebraicGeometry.isKoszulRegularImmersion_comp`, the Koszul-regular case of Tag 067Q). For closed immersions, `isKoszulRegularIdealSheaf_comp_of_isClosedImmersion` states it for the defining ideal sheaves; it is proved on affine charts: lift generators of one kernel and append them to generators of the other kernel to obtain generators for the composite. Koszul regularity of the concatenated sequence is checked using the quotient sequence and flat restriction to suitable affine opens. For ordinary immersions the proof passes to open neighbourhoods on which the immersions are closed and transports the result back.

`isKoszulRegularImmersion_iso_hom_comp` proves preservation under precomposition with an isomorphism using flat base change. The module docstring also announces the H₁-regular and quasi-regular cases and the versions for algebraic spaces (Tag 09S0), which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [067Q](https://stacks.math.columbia.edu/tag/067Q) | `isKoszulRegularImmersion_comp` | composition_koszul_regular |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 VII 1.7 | `isKoszulRegularImmersion_comp` |  |
| SGA | 6 VIII 1.1 | `isKoszulRegularImmersion_comp` |  |
| SGA | 6 VIII 1.3 | `isKoszulRegularImmersion_comp` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Spaces/RegularImmersionComposition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 8 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
