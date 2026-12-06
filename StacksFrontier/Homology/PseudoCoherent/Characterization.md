# Pseudo-coherence of biproduct summands

Module `StacksFrontier.Homology.PseudoCoherent.Characterization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For objects `K`, `L` of the derived category of modules over a ring `R` (not necessarily commutative, standard model), `isPseudoCoherentFrom_and_pseudoCoherent_of_biproduct` descends `m`-pseudo-coherence of `K ⊞ L` to both summands at the same cutoff `m`, and likewise descends full pseudo-coherence. A finite free approximation bounds the cohomology above for both summands. At a degree `N` above that bound both summands are `N`-pseudo-coherent, their cohomology vanishing from `N` on; from `N` down to `m`, a descending induction lowers the cutoff one degree at a time, using the two split triangles of the biproduct and the two-out-of-three property of `m`-pseudo-coherence. The full result uses the criterion in all degrees, `pseudoCoherent_iff_all`, which the file re-exports from `StacksDraft.PseudoCoherence` into the namespace `PseudoCoherence` together with the definitions and characterizations of pseudo-coherence that its module docstring describes.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [064X](https://stacks.math.columbia.edu/tag/064X) | `isPseudoCoherentFrom_and_pseudoCoherent_of_biproduct` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 2.12 | `isPseudoCoherentFrom_and_pseudoCoherent_of_biproduct` | necessity |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/Characterization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `PseudoCoherence.pseudoCoherent_iso`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
