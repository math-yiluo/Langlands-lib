# Pseudo-coherence descends from a finite principal cover

Module `StacksFrontier.Homology.PseudoCoherent.Local`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R` in `Type u`, a finite family `f i` generating the unit ideal and `K` in the derived category of `R`-modules in `Type (max v u)`, `isPseudoCoherentFrom_and_isPseudoCoherent_of_localization` descends `m`-pseudo-coherence of `K` from the derived localizations `localizationAwayFunctorAux (f i)` of `K`; this part is the lemma `isPseudoCoherentFrom_of_localization` of `StacksFrontier.Homology.PseudoCoherent.Locality`. It also descends full pseudo-coherence by applying that lemma at every integer, through `pseudoCoherent_iff_all`. The module docstring also announces `localizationAwayFunctorAux` as a definition of this file and descent along a faithfully flat ring map (Stacks 068R); the functor is defined in the imported locality file, and the faithfully flat result is not in this file.

The file also proves that scalar extension preserves kernels and finite limits for flat maps (`preservesKernel_extendScalars_of_flat`, `preservesFiniteLimits_extendScalars_of_flat`), and preserves cokernels and finite colimits for arbitrary commutative ring maps. Exactness of tensor with a flat scalar ring gives the kernel comparison, while right exactness gives the cokernel comparison.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [066D](https://stacks.math.columbia.edu/tag/066D) | `isPseudoCoherentFrom_and_isPseudoCoherent_of_localization` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/Local.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 6 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
