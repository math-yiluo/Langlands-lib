# Cohomological criteria over a Noetherian ring

Module `StacksFrontier.Homology.PseudoCoherent.Coherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For modules over a possibly noncommutative Noetherian ring `R` that is small in the module universe, and the standard model of the derived category, `pseudoCoherent_iff_boundedAbove_finite_homology` identifies `m`-pseudo-coherence with bounded-above cohomology and finite generation of `Hⁱ` for `i ≥ m`. Full pseudo-coherence is equivalent to the same upper bound and finite generation in every degree. A module in degree zero is pseudo-coherent exactly when it is finitely generated.

`finite_homology_of_finite_X` uses the Noetherian hypothesis to make a subquotient of a finite term finite. In the reverse direction finite free covers have finite kernels, so a syzygy induction with the two-out-of-three property makes every finite cohomology module pseudo-coherent; the bounded-above cohomology criterion assembles these. The module docstring also announces a criterion over coherent rings, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [066E](https://stacks.math.columbia.edu/tag/066E) | `pseudoCoherent_iff_boundedAbove_finite_homology` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 5.0 | `modulePseudoCoherentFrom_neg_natCast_of_finite` | partial |
| SGA | 6 I 5.0 | `modulePseudoCoherent_iff_finite` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/Coherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 12 are kept. The 8 left out are not needed by the results for which the extract is made: `StacksDraft.PseudoCoherence.finite_and_isCoherent_homology_of_pseudoCoherentFrom`, `StacksDraft.PseudoCoherence.isCoherent_homology`, `StacksDraft.PseudoCoherence.isCoherent_homology_of_finiteFree`, `StacksDraft.PseudoCoherence.isCoherent_iff_finitePresentation`, `StacksDraft.PseudoCoherence.modulePseudoCoherentFrom_neg_natCast_of_isCoherent`, `StacksDraft.PseudoCoherence.modulePseudoCoherentFrom_of_isCoherent`, `StacksDraft.PseudoCoherence.pseudoCoherentFrom_iff_finite_and_coherent_homology`, `StacksDraft.PseudoCoherence.pseudoCoherentFrom_iff_finite_and_coherent_homology_of_small`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 3 others belong to declarations left out.
