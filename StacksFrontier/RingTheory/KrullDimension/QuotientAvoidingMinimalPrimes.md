# Dimension drop for quotients avoiding minimal primes

Module `StacksFrontier.RingTheory.KrullDimension.QuotientAvoidingMinimalPrimes`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`ringKrullDim_quotient_succ_le_of_forall_notMem_minimalPrimes`: let R be a Noetherian ring and I an ideal with ¬ I ≤ p for every minimal prime p of R. Then `ringKrullDim (R ⧸ I) + 1 ≤ ringKrullDim R`, an inequality in `WithBot ℕ∞`.

The minimal primes are finitely many, so prime avoidance gives a ∈ I outside all of them. The support-dimension drop for M/aM with M = R gives dim R/(a) + 1 ≤ dim R, and R ⧸ I is a quotient of R/(a), so its dimension is no larger.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 16.1.2 | `ringKrullDim_quotient_succ_le_of_forall_notMem_minimalPrimes` | Noetherian rings |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/KrullDimension/QuotientAvoidingMinimalPrimes.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
