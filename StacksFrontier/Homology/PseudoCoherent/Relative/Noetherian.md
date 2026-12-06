# Relative pseudo-coherence over a Noetherian base

Module `StacksFrontier.Homology.PseudoCoherent.Relative.Noetherian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite-type algebra A over a Noetherian ring R, `relativePseudoCoherent_iff_boundedAbove_finite_homology` shows that relative m-pseudo-coherence of a derived object is equivalent to cohomological boundedness above together with finite generation of its cohomology modules in degrees at least m. Requiring the condition for all m amounts to finite generation in every cohomological degree and boundedness above. The module specialization identifies relative pseudo-coherence with finite generation. The proof applies Noetherian pseudo-coherence criteria over a polynomial presentation and compares finiteness and zero cohomology under restriction of scalars.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [067F](https://stacks.math.columbia.edu/tag/067F) | `relativePseudoCoherent_iff_boundedAbove_finite_homology` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/Relative/Noetherian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `PseudoCoherence.pseudoCoherentFrom_of_iso`, `PseudoCoherence.pseudoCoherent_iff_of_iso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
