# The finite-normalization criterion for universally Japanese rings

Module `StacksFrontier.RingTheory.Nagata.Japanese.N1Criterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isUniversallyJapanese_of_finiteType_isN1` proves that a commutative ring R is universally Japanese if every finite-type domain R-algebra is N-1. In the conclusion each such domain S has finite integral closure in every finite extension L of Frac(S), with the extension fields in the universe of R.

The proof clears denominators in a field basis (`exists_integral_smul`) to find finitely many elements integral over S that span L over Frac(S) (`exists_clearedBasis_spanning`). The S-algebra they generate is finite over S and hence finite type over R, and has fraction field L by `isFractionRing_of_span_eq_top`: the spanning hypothesis lets one clear a denominator into that subalgebra for every element of L. N-1 for the generated subalgebra gives its finite normalization inside L; this is also the integral closure of S in L. The helper `isN2_of_isN1_of_clearedBasis` packages these steps.

`isFractionRing_integralClosure` also identifies an algebraic field extension of Frac(S) as the fraction field of the integral closure of S there. `module_finite_integralClosure_of_isN1` transports N-1 from the canonical fraction field to a specified model.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0351](https://stacks.math.columbia.edu/tag/0351) | `isUniversallyJapanese_of_finiteType_isN1` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 6.3.7 | `isFractionRing_integralClosure` | special case |
| EGA | II 6.3.9 | `isFractionRing_integralClosure` | special case |
| EGA | IV 7.7.1 | `isUniversallyJapanese_of_finiteType_isN1` | N-1 ⇒ univ. Japanese |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Nagata/Japanese/N1Criterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
