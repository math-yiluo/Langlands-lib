# Dualizing complexes in dimension zero

Module `StacksFrontier.RingTheory.Dualizing.NormalizedZeroDimensional`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative Noetherian local ring of Krull dimension zero and `E` a chosen injective hull of its residue field. `nonempty_iso_single_injectiveHull_of_ringKrullDim_eq_zero` proves that a normalized dualizing complex `K` is isomorphic to `E` placed in degree zero. Indeed `A` has finite length, so the derived Hom–Matlis comparison applies to `A`, and evaluation at `1` identifies `Hom_A(A,E)` with `E` (using the corresponding universe lift as necessary).

`exists_shift_iso_single_injectiveHull_of_ringKrullDim_eq_zero` removes the normalization assumption: normalize an integral shift of `K`, apply the first result, then shift back. Both statements take an injective hull with a specified monomorphism from the residue field.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A7R](https://stacks.math.columbia.edu/tag/0A7R) | `nonempty_iso_single_injectiveHull_of_ringKrullDim_eq_zero` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 16.1.10 | `isFiniteLength_self_of_ringKrullDim_eq_zero` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/NormalizedZeroDimensional.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
