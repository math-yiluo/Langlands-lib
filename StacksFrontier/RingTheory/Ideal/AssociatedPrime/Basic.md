# Avoiding associated primes and finding a regular element

Module `StacksFrontier.RingTheory.Ideal.AssociatedPrime.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Ideal.exists_mem_isSMulRegular_iff_forall_associatedPrimes_not_le`: let R be a commutative Noetherian ring, I an ideal of R and M an R-module whose set `associatedPrimes R M` of associated primes is finite (hypothesis `hM`). Then I contains an element acting injectively on M exactly when I is contained in no associated prime of M. It is the statement `Stacks.AssociatedPrimes.Avoidance.solution`, proved by writing the non-regular elements as the union of the associated primes and applying finite prime avoidance.

The facts that M is zero exactly when it has no associated prime are Mathlib's `associatedPrimes.eq_empty_of_subsingleton` and `associatedPrimes.nonempty`. The module docstring also announces two results on algebras of finite type over a field of positive dimension; the file does not contain them.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00LL](https://stacks.math.columbia.edu/tag/00LL) | `Ideal.exists_mem_isSMulRegular_iff_forall_associatedPrimes_not_le` |  |
| [0587](https://stacks.math.columbia.edu/tag/0587) | `associatedPrimes.eq_empty_of_subsingleton` | the direction M = 0 implies Ass(M) = 0 |
| [0587](https://stacks.math.columbia.edu/tag/0587) | `associatedPrimes.nonempty` | the converse, contrapositively: a nontrivial module has an associated prime |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 2 III 2.1 | `Ideal.exists_mem_isSMulRegular_iff_forall_associatedPrimes_not_le` | (ii) <=> (iv) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Ideal/AssociatedPrime/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `exists_mem_nonZeroDivisors_not_isUnit`, `infinite_setOf_isMaximal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
