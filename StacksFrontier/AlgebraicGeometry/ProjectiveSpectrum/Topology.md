# The empty zero-locus criterion on Proj

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpectrum.Topology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a bundled homogeneous ideal I in a nonnegatively graded commutative ring A, `zeroLocus_empty_iff_irrelevant_le_radical` proves that V₊(I) is empty exactly when the irrelevant ideal A₊ lies in √I (Tag 00JP, assertion 10).

The proof expresses emptiness as saying that every relevant homogeneous prime containing I is impossible. Equivalently every homogeneous prime containing I contains the irrelevant ideal. The radical of a homogeneous ideal is detected by those homogeneous primes, giving the conclusion. The module docstring also announces assertions (1)–(5), (8) and (9) of Tag 00JP (openness and products of the D₊(f), the standard-open basis, and the description of closed sets); they are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00JP](https://stacks.math.columbia.edu/tag/00JP) | `zeroLocus_empty_iff_irrelevant_le_radical` | Assertion (10): for a homogeneous ideal `I`, `V₊(I) = ∅` if and only if `S₊ ⊆ √I`. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.3.9 | `le_radical_iff_of_isHomogeneous` | more general |
| EGA | II 2.3.16 | `zeroLocus_empty_iff_irrelevant_le_radical` |  |
| EGA | II 2.3.13 | `zeroLocus_empty_iff_irrelevant_le_radical` | more general |
| EGA | II 2.3.2 | `zeroLocus_empty_iff_irrelevant_le_radical` | V₊(S₊)=∅ |
| EGA | II 8.3.4 | `zeroLocus_empty_iff_irrelevant_le_radical` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpectrum/Topology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 3 are kept. The 7 left out are not needed by the results for which the extract is made: `ProjectiveSpectrum.basicOpen_eq_basicOpen_proj_zero_sup_iSup`, `ProjectiveSpectrum.basicOpen_eq_iSup_basicOpen_mul_of_mem_zero`, `ProjectiveSpectrum.basicOpen_mul_of_mem`, `ProjectiveSpectrum.exists_homogeneousIdeal_eq_zeroLocus_of_isClosed`, `ProjectiveSpectrum.isClosed_zeroLocus_homogeneousIdeal`, `ProjectiveSpectrum.isOpen_basicOpen_of_mem`, `ProjectiveSpectrum.isTopologicalBasis_basicOpen_of_pos`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
