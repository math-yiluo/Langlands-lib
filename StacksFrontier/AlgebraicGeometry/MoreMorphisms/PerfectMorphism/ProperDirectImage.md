# Pseudo-coherence of perfect proper derived direct images

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.ProperDirectImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Noetherian base S, a perfect proper morphism f : X → S and a perfect complex E on X, `isPseudoCoherent_derivedPushforward_of_isPerfect` proves that Rf_*E is pseudo-coherent, the pseudo-coherence part of Tag 0B6G.

The auxiliary `isCoherent_homology_and_bounds_of_isPerfect` only needs f quasi-compact and locally of finite type over the Noetherian base. It gives coherent cohomology in every degree and upper and lower bounds for E. The proper-support pseudo-coherence theorem then applies: every closed subset of X is proper over S, and the required affine-base coherent direct-image theorem (Tag 02O5) is supplied rather than assumed.

Two further theorems upgrade this to perfectness: `isPerfect_derivedPushforward_of_isPerfect_of_locallyHasFiniteTorDimension` assumes locally finite Tor dimension of Rf_*E, and `isPerfect_derivedPushforward_of_isPerfect_of_forall_affineOpen` instead assumes finite Tor dimension of the restricted derived pushforward on every affine base open. Neither bound is supplied by those two statements. The module docstring also lists, as a result of the file, that locally finite Tor dimension follows from finite Tor dimension on each affine open; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B6G](https://stacks.math.columbia.edu/tag/0B6G) | `isPseudoCoherent_derivedPushforward_of_isPerfect` | the pseudo-coherence half of the conclusion: Rf_*E is a pseudo-coherent object of D(𝒪_S), proved under the source's own hypotheses and no others |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 0 3.1 | `isCoherent_homology_and_bounds_of_isPerfect` | partial |
| SGA | 6 0 3.1 | `isPseudoCoherent_derivedPushforward_of_isPerfect` | partial |
| SGA | 6 XIV 2.2 | `isPseudoCoherent_derivedPushforward_of_isPerfect` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/ProperDirectImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.PerfectProperDirectImage.locallyHasFiniteTorDimension_of_forall_affineOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
