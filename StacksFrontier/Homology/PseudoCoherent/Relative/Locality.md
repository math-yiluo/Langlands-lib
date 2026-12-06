# Relative pseudo-coherence on finite principal covers

Module `StacksFrontier.Homology.PseudoCoherent.Relative.Locality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be of finite type over a commutative ring R, with R, A and the modules in one universe, and let a family fᵢ in A indexed by a finite type generate the unit ideal. The theorem `relativelyPseudoCoherent_iff_localizationAway_of_span_eq_top` states that K in D(A) is relatively m-pseudo-coherent over R exactly when every localization of K away from fᵢ (formed with `localizationAwayFunctorAux`) is, still relative to R; it states the same equivalence for relative pseudo-coherence in every degree.

Passing to the localizations is the localization result for relative pseudo-coherence with the base unchanged. For the converse, fix a polynomial presentation of A, lift the fᵢ to it and adjoin one kernel element so that the lifts generate the unit ideal. On the extra principal open the restricted object vanishes. On the others, flatness of localization identifies localizing after restriction of scalars with restriction along the localized presentation, and the presentation of a principal localization by a polynomial ring modulo a regular element turns the hypothesis into absolute pseudo-coherence. The ordinary finite-cover criterion for pseudo-coherence over the polynomial ring then applies.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [067E](https://stacks.math.columbia.edu/tag/067E) | `relativelyPseudoCoherent_iff_localizationAway_of_span_eq_top` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/Relative/Locality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 23 are kept. The 5 left out are not needed by the results for which the extract is made: `PseudoCoherence.extendScalarsAlgebraMapObjIso_hom_tmul`, `PseudoCoherence.homology_isZero_iff_localizationAway`, `PseudoCoherence.isPseudoCoherentFrom_restrictScalars_of_ringEquiv`, `PseudoCoherence.relativelyPseudoCoherentFrom_baseRingEquiv_iff`, `PseudoCoherence.relativelyPseudoCoherentFrom_of_baseRingEquiv`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
