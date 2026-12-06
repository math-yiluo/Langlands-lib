# Pseudo-coherence and coherent cohomology on Noetherian schemes

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.Noetherian.CoherentHomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `X` locally Noetherian and `E` with quasi-coherent cohomology, `isCoherent_homology_of_isPseudoCoherentFrom` proves coherence of `Hⁱ(E)` for `i ≥ m` if `E` is `m`-pseudo-coherent. One uses local strictly perfect approximations: their cohomology is coherent, and the given cohomology is locally isomorphic to it above the cutoff and a quotient of it at the cutoff. A quasi-coherent quotient of a coherent module on a locally Noetherian scheme is coherent (Tag 01Y1), and coherence is local.

If `X` is Noetherian, `isPseudoCoherentFrom_iff_coherent_homology` identifies `m`-pseudo-coherence in `D_QCoh(𝒪_X)` with boundedness above and coherence in degrees `i ≥ m`. The forward implication uses the bound above of `isBoundedAbove_of_isPseudoCoherentFrom`; the reverse uses that a coherent module in degree zero is pseudo-coherent in every degree, assembled by the cohomological criterion (Tag 09V8). `isPseudoCoherent_iff_boundedAbove_coherent_homology` gives the all-degrees form, `D⁻_Coh(𝒪_X)`. It does not assert boundedness below or finite Tor dimension.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08E8](https://stacks.math.columbia.edu/tag/08E8) | `isPseudoCoherentFrom_iff_coherent_homology` | equivalence in degree m |
| [08E8](https://stacks.math.columbia.edu/tag/08E8) | `isPseudoCoherent_iff_boundedAbove_coherent_homology` | identification with D⁻_Coh |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 3.5 | `isPseudoCoherentFrom_iff_coherent_homology` | b), Noetherian scheme |
| SGA | 6 I 3.5 | `isPseudoCoherent_iff_boundedAbove_coherent_homology` | b) last claim, Noeth X |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/Noetherian/CoherentHomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
