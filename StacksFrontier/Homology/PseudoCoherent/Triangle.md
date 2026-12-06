# Pseudo-coherence in distinguished triangles

Module `StacksFrontier.Homology.PseudoCoherent.Triangle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let K → L → M → K[1] be a distinguished triangle in the derived category of modules over a ring R (ring and module universes independent). The file proves Stacks 064R. Here m-pseudo-coherence is `IsPseudoCoherentFrom K m` of an imported file: a map from a bounded complex of finite free modules inducing isomorphisms on `H^i` for i > m and a surjection on `H^m`.

## Main results

- `PseudoCoherence.isPseudoCoherent_of_distinguished_one`: if K is (m + 1)-pseudo-coherent and L is m-pseudo-coherent, then M is m-pseudo-coherent.
- `PseudoCoherence.isPseudoCoherent_of_distinguished_two`: if K and M are m-pseudo-coherent, then L is m-pseudo-coherent.
- `PseudoCoherence.isPseudoCoherent_of_distinguished_three`: if L is (m + 1)-pseudo-coherent and M is m-pseudo-coherent, then K is (m + 1)-pseudo-coherent.

## Proof

For the first statement, `pseudoCoherent_witness_truncGE` replaces the witness `P → K` by its brutal truncation `truncGEaux.Ptrunc (m + 1) P` (the terms of `P` in degrees ≥ m + 1, zero below, with inclusion `truncGEaux.ιmap`), which is still bounded finite free, strictly in degrees ≥ m + 1, with the same cohomology conditions. `exists_chainMap_lift` then lifts it to a chain map `γ : P ⟶ E` into the witness of L: the cone of the witness of L lies in degrees ≤ m − 1, maps into it from the truncated complex vanish (`hom_eq_zero_of_isKProjective_isStrictlyGE_isLE`), and K-projectivity realizes the lift by a chain map. `exists_triangleMorphism_of_lift` takes the mapping cone of `γ`, again bounded finite free, and completes to a morphism of distinguished triangles; the five lemma on the long exact cohomology sequences (`isIso_homology_of_triangleMorphism`, Stacks 05QB, and `epi_homology_of_triangleMorphism`, Stacks 05QA) gives the conditions on the map from the cone to M. The second and third statements apply the first to the inverse-rotated and rotated triangles, using the shift of `IsPseudoCoherentFrom`.

## Watch for

- The truncation is the brutal one, not Mathlib's canonical `CochainComplex.truncGE`, whose term at the cutoff need not be free.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [064R](https://stacks.math.columbia.edu/tag/064R) | `isPseudoCoherent_of_distinguished_one` | (1) |
| [064R](https://stacks.math.columbia.edu/tag/064R) | `isPseudoCoherent_of_distinguished_two` | (2) |
| [064R](https://stacks.math.columbia.edu/tag/064R) | `isPseudoCoherent_of_distinguished_three` | (3) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 11.5.1 | `Ptrunc` | special case |
| SGA | 4 XVII 1.1.16 | `Ptrunc` | special case |
| EGA | 0 11.5.1 | `ιmap` | special case |
| EGA | 0 11.5.1 | `PtruncXIso` | partial |
| SGA | 4 XVII 1.1.16 | `PtruncXIso` | partial |
| SGA | 4 XVII 1.1.16 | `Ptrunc_strictlyGE` | partial |
| SGA | 6 I 2.6 | `isPseudoCoherent_of_distinguished_one` | special case |
| SGA | 6 III 1.4 | `isPseudoCoherent_of_distinguished_one` | special case |
| SGA | 6 I 2.5 | `isPseudoCoherent_of_distinguished_two` | b), modules over a ring |
| SGA | 6 I 2.6 | `isPseudoCoherent_of_distinguished_two` | special case |
| SGA | 6 III 1.4 | `isPseudoCoherent_of_distinguished_two` | special case |
| SGA | 6 I 2.6 | `isPseudoCoherent_of_distinguished_three` | special case |
| SGA | 6 III 1.4 | `isPseudoCoherent_of_distinguished_three` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/Triangle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 13 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
