# Complete intersections after extension of the ground field

Module `StacksFrontier.RingTheory.CompleteIntersection.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite-type `k`-algebra `S`, a field extension `K/k` and a pushout `S' ≃ K ⊗_k S` (`Algebra.IsPushout k K S S'`), `Algebra.IsPushout.isCompleteIntersection_localization_atPrime_iff` (a restatement of `Stacks.CompleteIntersection.BaseChange.solution`) says that `S'_{q'}` is a complete intersection over `K` if and only if `S_q` is one over `k`, where `q'` lies over `q`. Both local rings may be given as abstract localization models with compatible `K`-, resp. `k`-algebra structures.

The proof base-changes a finite polynomial presentation. The relative dimension formula gives the same height difference `c` for the inverse-image primes on the two sides, and the corresponding local map of polynomial localizations is flat. `spanFinrank_top_eq_finrank_residueField` reads the minimal number of generators of a finite module over a local ring off its reduction to the residue field. Base change along a local map preserves this number (`spanFinrank_top_tensorProduct_eq`); for a finitely generated ideal and a flat local map, the extended ideal needs as many generators as the ideal (`spanFinrank_map_of_flat_of_isLocalHom`). Thus the criteria at a prime (Stacks 00SG and 00SC) apply with the same bound `c` on both localized kernels.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00SI](https://stacks.math.columbia.edu/tag/00SI) | `Algebra.IsPushout.isCompleteIntersection_localization_atPrime_iff` | The base change `S' = K ⊗_k S` is an arbitrary pushout square `Algebra.IsPushout k K S S'`, the shape of the sibling 00SJ; the source's literal form satisfies it. The source's corresponding prime `q` is the contraction of `q'`, spelled `Ideal.LiesOver`, and the two local rings are abstract localizations at `q`, resp. `q'`, with the `k`-, resp. `K`-algebra structure induced from `S`, resp. `S'`, as in item (1) of Lemma 00SG. A complete intersection over a field (Definition 00SD) is `IsCompleteIntersection`. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 18.10.21 | `spanFinrank_top_eq_finrank_residueField` | more general |
| SGA | 1 IV 4.4 | `spanFinrank_top_eq_finrank_residueField` | more general |
| EGA | IV 2.5.8.9 | `spanFinrank_top_tensorProduct_eq` | partial |
| EGA | IV 19.3.4 | `Algebra.IsPushout.isCompleteIntersection_localization_atPrime_iff` | affine case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/CompleteIntersection/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
