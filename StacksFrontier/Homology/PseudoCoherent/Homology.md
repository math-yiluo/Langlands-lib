# Finiteness and finite presentation of top cohomology

Module `StacksFrontier.Homology.PseudoCoherent.Homology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an object `K` of the derived category of modules over a ring `R`, `finite_homology_of_isPseudoCoherentFrom` gives finite generation of `Hᵐ(K)` when `K` is `m`-pseudo-coherent and `Hⁱ(K) = 0` for `i > m`. `finitePresentation_homology_succ_of_isPseudoCoherentFrom` gives finite presentation of `Hᵐ⁺¹(K)` when `K` is `m`-pseudo-coherent and the vanishing holds for `i > m + 1`. The finite free approximation is only surjective on cohomology in degree `m` but is an isomorphism in degree `m + 1`.

`finite_homology_of_finiteFree` and `finitePresentation_homology_succ_of_finiteFree` prove the corresponding cochain assertions for bounded-above complexes of finitely generated free modules. Splitting exact upper-degree sequences gives finite projective cycles; the top cohomology is then a quotient by the incident differential. In the finite presentation case the cycles in degree `m + 1` are finite projective, hence finitely presented, and `Hᵐ⁺¹` is their quotient by the image of the finite module in degree `m`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [064S](https://stacks.math.columbia.edu/tag/064S) | `finite_homology_of_isPseudoCoherentFrom` | (1) |
| [064S](https://stacks.math.columbia.edu/tag/064S) | `finitePresentation_homology_succ_of_isPseudoCoherentFrom` | (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 1.3 | `finite_projective_ker` | more general |
| SGA | 6 I 2.1.1 | `finite_homology_of_finiteFree` | special case |
| SGA | 6 I 2.1.1 | `finitePresentation_homology_succ_of_finiteFree` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/Homology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
