# Recognition of pseudo-coherent complexes

Module `StacksFrontier.Homology.PseudoCoherent.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For modules over a ring, pseudo-coherence means representability by a bounded-above complex of finite free modules. An `m`-pseudo-coherent approximation uses a bounded finite free complex and induces cohomology isomorphisms above `m` and an epimorphism in degree `m`.

`pseudoCoherent_iff_pseudoCoherentFrom_all_iff_finiteProjective` identifies pseudo-coherence with admitting such approximations in all degrees and with admitting a bounded-above finite projective representative. It also produces a finite free representative zero above `b` whenever `K` is pseudo-coherent and its cohomology vanishes above `b`. The proof builds a finite free representative as the colimit of a sequence of approximations, each extended one degree further down through a mapping cone with finitely generated cohomology; for a finite projective representative that finiteness comes from splitting off projective images as finite projective summands.

`pseudoCoherent_iff_all_of_small` transports the all-degree criterion by shrinking the coefficient ring to the module universe. `pseudoCoherent_iff_all` removes that hypothesis: if the coefficient ring is not small in the carrier universe, every finite free model in that universe is zero, so having approximations in all degrees forces every cohomology object to be zero. The all-degree criterion therefore does not require the module carrier universe to contain the ring. The finite projective representative theorem displayed above is stated with the carrier universe enlarged to include it.

The file also proves that both forms of pseudo-coherence are invariant under isomorphism, preserved by exact functors that preserve finite free modules (`exactFunctor_preserves_pseudoCoherent`) and by coefficient ring isomorphisms (`pseudoCoherent_iff_of_ringEquiv`). The module docstring also announces the two-out-of-three property along distinguished triangles and a separate bounded-representative statement; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [064U](https://stacks.math.columbia.edu/tag/064U) | `pseudoCoherent_iff_pseudoCoherentFrom_all_iff_finiteProjective` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 2.1.1 | `finite_homology_of_boundedAbove_finiteProjective` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 61 declarations of the source file 59 are kept. The 2 left out are not needed by the results for which the extract is made: `StacksDraft.PseudoCoherence.exists_finiteFree_representative_le`, `StacksDraft.PseudoCoherence.isPseudoCoherent_of_distinguished`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
