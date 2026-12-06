# Scheme-theoretic density and equality of morphisms

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Closure.SchemeTheoreticallyDense`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An open U of a scheme X is scheme-theoretically dense (`Scheme.Opens.IsSchemeTheoreticallyDense`) when for every open V of X the inclusion of U ∩ V into V is scheme-theoretically dominant. Such a U has scheme-theoretically dominant inclusion; `isSchemeTheoreticallyDense_iff_isSchemeTheoreticallyDominant` proves the converse when U.ι is quasi-compact, by base change along V.ι.

`eq_of_isSchemeTheoreticallyDominant_ι`: two morphisms f, g : X ⟶ Y over S, with Y separated over S, that agree on an open U with U.ι scheme-theoretically dominant, are equal. Their equalizer is a closed immersion through which U.ι factors, so its kernel vanishes and it is an isomorphism. `eq_of_isSchemeTheoreticallyDense` is the same under scheme-theoretic density of U.

The module docstring also announces stability under intersection and a criterion by the image; the file does not hold them.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01RB](https://stacks.math.columbia.edu/tag/01RB) | `IsSchemeTheoreticallyDense` | part (2) |
| [01RD](https://stacks.math.columbia.edu/tag/01RD) | `isSchemeTheoreticallyDense_iff_isSchemeTheoreticallyDominant` |  |
| [01RH](https://stacks.math.columbia.edu/tag/01RH) | `eq_of_isSchemeTheoreticallyDominant_ι` | hypothesis: the scheme-theoretic closure of `U` in `X` is `X`, i.e. `U.ι` is scheme-theoretically dominant |
| [01RB](https://stacks.math.columbia.edu/tag/01RB) | `AlgebraicGeometry.Scheme.Hom.image` | part (1): the scheme-theoretic closure of an open subscheme |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 IX 4.1 | `IsSchemeTheoreticallyDense` | single open subscheme |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Closure/SchemeTheoreticallyDense.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Opens.isSchemeTheoreticallyDense_inf`, `AlgebraicGeometry.isSchemeTheoreticallyDominant_iff_isIso_imageι`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
