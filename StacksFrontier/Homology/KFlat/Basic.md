# Tensor exactness and K-flat complexes

Module `StacksFrontier.Homology.KFlat.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For integer-indexed cochain complexes of modules over a commutative ring `R` (modules in the universe of `R`), `KFlatTwoOutOfThree.tensor_shortExact` shows that a short exact sequence `0 ⟶ K₁ ⟶ K₂ ⟶ K₃ ⟶ 0` with every term of `K₃` flat stays short exact after tensoring on the left by any complex `L`. On each `(p, q)`-summand, flatness of `K₃^q` preserves the monomorphism and right exactness of the tensor product gives exactness in the middle and the epimorphism; direct sums over `p + q = n` (`DirectSum.lmap_exact`, `cofanMap_exact`) give the termwise result.

`KFlatTwoOutOfThree.kFlat_X₃` proves that `K₃` is K-flat when `K₁` and `K₂` are and `K₃` is termwise flat: for an acyclic `L`, the long exact homology sequence of the tensored sequence makes `L ⊗ K₃` acyclic (`acyclic_X₃_of_acyclic_X₁_X₂`). `CochainComplex.StacksKFlat.tensor` gives closure under the total tensor product: for acyclic `M`, K-flatness of `K` and then of `L` makes `(M ⊗ K) ⊗ L` acyclic, and the associator transfers this to `M ⊗ (K ⊗ L)`.

The comment at the head of the file announces the full two-out-of-three statement; only the direction giving K-flatness of `K₃` is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0795](https://stacks.math.columbia.edu/tag/0795) | `CochainComplex.StacksKFlat.tensor` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 6.1.2 | `tensor_f_mono` | partial |
| EGA | 0 6.7.4 | `tensor_f_mono` | partial |
| EGA | IV 2.1.8 | `tensor_f_mono` | (i) |
| SGA | 1 IV 1.1 | `tensor_f_mono` | (i) |
| SGA | 4 XVII 4.1.1 | `tensor_f_mono` | (ii) |
| SGA | 7 VII 3.7.6 | `tensor_exact_at` | partial |
| EGA | 0 6.7.4 | `degreewise_shortExact` | partial, special case |
| EGA | IV 2.1.8 | `degreewise_shortExact` | (i), special case |
| SGA | 1 IV 1.1 | `degreewise_shortExact` | more general |
| SGA | 4 XVII 4.1.1 | `degreewise_shortExact` | (ii), special case |
| EGA | 0 6.1.2 | `tensor_shortExact` | more general |
| EGA | IV 2.1.8 | `tensor_shortExact` | (i), special case |
| SGA | 1 IV 1.1 | `tensor_shortExact` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KFlat/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 24 are kept. The 5 left out are not needed by the results for which the extract is made: `KFlatTwoOutOfThree.Cx`, `KFlatTwoOutOfThree.acyclic_X₁_of_acyclic_X₂_X₃`, `KFlatTwoOutOfThree.kFlat_X₁`, `KFlatTwoOutOfThree.kFlat_X₂`, `KFlatTwoOutOfThree.kFlat_two_out_of_three`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CochainComplex.KFlat.tensor` is `CochainComplex.StacksKFlat.tensor` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 13 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
