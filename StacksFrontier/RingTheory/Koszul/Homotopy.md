# Null homotopies and annihilators for Koszul complexes

Module `StacksFrontier.RingTheory.Koszul.Homotopy`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The entries of a finite sequence over a commutative ring act by null-homotopic multiplication on its Koszul complex. Their ideal therefore annihilates every Koszul homology module.

For a sequence f indexed by `Fin r`, `Koszul.wedgeLeft` is left exterior multiplication by the i-th standard basis vector, restricted from exterior degree n to n + 1. The theorem `Koszul.nullHomotopic` uses these maps to exhibit a homotopy from multiplication by fᵢ to zero on `Koszul.seqComplex f`. The tagged theorem `Koszul.koszulSeq_smul_nullHomotopic_and_span_le_annihilator` packages existence of these homotopies for the generators with annihilation by the whole ideal in every homological degree.

The proof specializes `koszul_scalar_eq_homotopy` (Tag 0626) to the sequence functional and a basis vector. In degree zero contraction vanishes on scalars. The general lemma `Koszul.homologyMap_smul_id` identifies the map on homology induced by a scalar multiple of the identity with multiplication by that scalar. Homotopic maps induce equal maps on homology, so each generator acts by zero.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0663](https://stacks.math.columbia.edu/tag/0663) | `koszulSeq_smul_nullHomotopic_and_span_le_annihilator` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 1.1.7 | `wedgeLeft` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Koszul/Homotopy.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
