# Finite free resolutions and criteria for pseudo-coherence

Module `StacksFrontier.Homology.PseudoCoherent.Module`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring R with `Small.{v} R` and a derived category of R-modules in universe v, `modulePseudoCoherent_iff_finiteness_and_resolutions_of_small` gives the criteria for a module M in degree zero: 0-pseudo-coherence means finite generation; (−1)-pseudo-coherence means finite presentation; for d : ℕ, (−d)-pseudo-coherence means a full augmented resolution whose terms through index d are finite free (`HasFiniteFreeResolutionOfLength`). No vanishing above d is imposed. Full pseudo-coherence means a resolution with every term finite free. The forward directions read off a chosen resolution built from iterated syzygies of finite free covers; the converse goes by induction on d, passing to a resolution of the kernel of the augmentation. `HasFiniteFreeResolutionUpTo` defines an exact sequence Rᵃⁿ → ⋯ → Rᵃ⁰ → M → 0 but is not used in these results.

For a complex K with Kⁱ = 0 above some bound, `pseudoCoherentFrom_and_pseudoCoherent_of_boundedAbove` deduces m-pseudo-coherence if each Kⁱ[0] is (m−i)-pseudo-coherent, by induction using the brutal truncation triangles. `pseudoCoherentFrom_and_pseudoCoherent_of_boundedAbove_cohomology` assumes only that Hⁱ(K) vanishes above some bound and obtains the same conclusion when each Hⁱ(K)[0] is (m−i)-pseudo-coherent, using the truncation triangles of the t-structure. In either case, full pseudo-coherence of all the corresponding modules gives full pseudo-coherence of the object. These two results need no smallness of R.

The module docstring also announces the unlifted four-part characterization and three criteria from vanishing and finiteness of cohomology near degree m; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [064P](https://stacks.math.columbia.edu/tag/064P) | `HasFiniteFreeResolutionUpTo` |  |
| [064Y](https://stacks.math.columbia.edu/tag/064Y) | `pseudoCoherentFrom_and_pseudoCoherent_of_boundedAbove` |  |
| [066B](https://stacks.math.columbia.edu/tag/066B) | `pseudoCoherentFrom_and_pseudoCoherent_of_boundedAbove_cohomology` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 2.9 | `finitePresentation_of_modulePseudoCoherentFrom` | (ii)⇒(i) |
| SGA | 6 I 2.9 | `modulePseudoCoherentFrom_neg_one_of_finitePresentation` | (i)⇒(ii) |
| SGA | 6 I 2.11 | `pseudoCoherentFrom_of_bound` | Part a), special case |
| SGA | 5 VIII 5.1 | `pseudoCoherentFrom_and_pseudoCoherent_of_boundedAbove` | 'if' direction |
| SGA | 6 I 2.11 | `pseudoCoherentFrom_and_pseudoCoherent_of_boundedAbove` | Part a), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/Module.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 50 declarations of the source file 45 are kept. The 5 left out are not needed by the results for which the extract is made: `StacksDraft.PseudoCoherence.isPseudoCoherentFrom_of_finitePresentation_next_homology`, `StacksDraft.PseudoCoherence.isPseudoCoherentFrom_of_finite_top_homology`, `StacksDraft.PseudoCoherence.isPseudoCoherentFrom_of_single_finitePresentation`, `StacksDraft.PseudoCoherence.isPseudoCoherentFrom_of_vanishing_and_finite_homology`, `StacksDraft.PseudoCoherence.modulePseudoCoherent_iff_finiteness_and_resolutions`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.
