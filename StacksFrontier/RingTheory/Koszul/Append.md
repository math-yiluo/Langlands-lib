# Koszul complexes of concatenated sequences

Module `StacksFrontier.RingTheory.Koszul.Append`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring R, the Koszul complex of the concatenation of two finite sequences is the total tensor product of their Koszul complexes. The isomorphism respects the homological signs.

`Koszul.totTensor` is Mathlib's monoidal tensor product of ℕ-indexed chain complexes of R-modules. Its degree n term is the direct sum of tensor products of terms in degrees p and q with p + q = n. On x ⊗ y with x of degree p, the differential is dx ⊗ y plus x ⊗ dy multiplied by the sign (−1) to the power p.

`Koszul.seqComplexAppendIsoTotTensor` constructs the chain isomorphism for f and g indexed by `Fin r` and `Fin s`, using `Fin.append` for the concatenation. `Koszul.seqComplex_append_iso_totTensor` states existence as `Nonempty` of the isomorphism type. `Koszul.seqComplexAppendXIso` gives each degree component, and `Koszul.totTensorXIsoDirectSum` identifies the corresponding tensor-product term with the algebraic direct sum.

The proof splits the exterior power of the concatenated free module by bidegree. Checking on pure tensors and using the graded Leibniz rule for contraction identifies the appended differential with `Koszul.totDiffDirectSum`, which the file also identifies with Mathlib's total differential.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0664](https://stacks.math.columbia.edu/tag/0664) | `seqComplex_append_iso_totTensor` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 1.1.10 | `totTensor` | Clause (i), special case |
| SGA | 4 XVII 4.1.6 | `totTensor` | special case |
| SGA | 7 VII 3.6 | `totTensor` | special case |
| SGA | 7 VII 3.8.8 | `totTensor` | special case |
| EGA | III 1.1.1 | `seqComplexAppendIsoTotTensor` | (f) |
| EGA | III 1.1.1 | `seqComplex_append_iso_totTensor` | (f) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Koszul/Append.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 27 are kept. The 1 left out are not needed by the results for which the extract is made: `Koszul.totTensor_def`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
