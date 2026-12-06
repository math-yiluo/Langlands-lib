# Regular local presentations of minimal embedding dimension

Module `StacksFrontier.RingTheory.CompleteLocalRing.MinimalRegularPresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsRegularLocalRing.exists_surjective_spanFinrank_maximalIdeal_eq` replaces a surjection `φ : S → R` from a regular local ring onto a local ring by one with source of embedding dimension equal to that of `R`. If the kernel is inside `𝔪_S²`, the original embedding dimensions already agree. Otherwise quotient by a kernel element in `𝔪_S ∖ 𝔪_S²`; this preserves regular locality and strictly lowers the generator number of the maximal ideal, allowing induction.

`IsLocalRing.exists_isRegularLocalRing_surjective_spanFinrank_maximalIdeal_eq` applies the result to a Noetherian complete local ring `R` using its Cohen presentation by power series over a field or a Cohen ring. The source of the resulting surjection is asserted regular local with the required generator count.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 2 IV 4.8 | `IsLocalRing.exists_isRegularLocalRing_surjective_spanFinrank_maximalIdeal_eq` |  |
| SGA | 2 IX 1.5 | `IsLocalRing.exists_isRegularLocalRing_surjective_spanFinrank_maximalIdeal_eq` |  |
| SGA | 2 IX 2.3 | `IsLocalRing.exists_isRegularLocalRing_surjective_spanFinrank_maximalIdeal_eq` |  |
| SGA | 2 XIV 5.2 | `IsLocalRing.exists_isRegularLocalRing_surjective_spanFinrank_maximalIdeal_eq` | more general |
| SGA | 2 XIV 5.3 | `IsLocalRing.exists_isRegularLocalRing_surjective_spanFinrank_maximalIdeal_eq` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/CompleteLocalRing/MinimalRegularPresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
