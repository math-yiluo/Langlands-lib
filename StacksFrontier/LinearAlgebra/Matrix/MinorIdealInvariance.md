# Presentation independence of ideals of minors

Module `StacksFrontier.LinearAlgebra.Matrix.MinorIdealInvariance`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A`, `B` be matrices over a commutative ring `R` with `n`, `m` rows and arbitrary column types. If `Rⁿ` and `Rᵐ` modulo the column spans of `A` and `B` are linearly equivalent, `minorIdeal_eq_of_quotientLinearEquiv` gives `I_{n-k}(A) = I_{m-k}(B)` for every natural number `k`. The sizes use truncated subtraction, so size zero gives the unit ideal when the cutoff reaches the corresponding row count.

The proof identifies the minors of a generating matrix with those formed from arbitrary vectors in its column span, by multilinearity. A Schanuel argument gives an automorphism of the sum of the two finite free modules relating the stabilized column spans. Invariance under invertible row changes and the block formula with an identity matrix give the equality after removing stabilization.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07Z8](https://stacks.math.columbia.edu/tag/07Z8) | `minorIdeal_eq_of_quotientLinearEquiv` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 7 VI 4.16 | `minorIdeal_eq_of_quotientLinearEquiv` | Section 5, special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/LinearAlgebra/Matrix/MinorIdealInvariance.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
