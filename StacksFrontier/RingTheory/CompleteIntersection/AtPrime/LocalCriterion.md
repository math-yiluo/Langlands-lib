# Conormal and regular sequence criteria in a local ring

Module `StacksFrontier.RingTheory.CompleteIntersection.AtPrime.LocalCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a Noetherian local ring `A`, `Ideal.spanFinrank_top_cotangent_eq_spanFinrank` identifies the minimal numbers of generators of a proper ideal `I` and of `I/I²` over `A/I`, using Nakayama's lemma for lifts of generators. In any commutative ring, `Ideal.free_and_finrank_cotangent_of_isWeaklyRegular` shows that a weakly regular list generating a proper ideal gives a free conormal module of rank its length; induction on a relation forces each of its coefficients into the ideal.

If `A` is moreover Cohen–Macaulay (`Module.IsMaximalCohenMacaulay A A`) and `dim (A/I) + c = dim A`, `Module.IsMaximalCohenMacaulay.tfae_spanFinrank_cotangent` equates generation of `I` by at most `c` elements, generation of `I/I²` by at most `c` elements, freeness of `I/I²` of rank `c`, and generation of `I` by a regular sequence. Krull's height bound gives `c ≤` the number of generators of `I`, and the Cohen–Macaulay regularity criterion gives a regular sequence when that number is `c` (`Module.IsMaximalCohenMacaulay.isRegular_of_ofList_eq`); a regular sequence generating `I` has length `c` (`RingTheory.Sequence.IsRegular.length_eq_of_ofList_eq`). By Nakayama, any list of length `c` generating `I` modulo `𝔪I` is regular (`Module.IsMaximalCohenMacaulay.isRegular_of_sup_mul_eq`).

For a presentation of an algebra over a field with finitely many variables and a prime `q` of the quotient, `Algebra.Generators.spanFinrank_ker_map_le_iff_exists_isRegular` applies the criterion to the kernel localized at the prime `q'` above `q`, assuming `height q' = height q + c`; the localized polynomial ring is regular, hence Cohen–Macaulay. The quotient of that local ring by the localized kernel has dimension `height q` (`ringKrullDim_quotient_map_ker_eq_height`). The result gives the generator bound versus regular sequence generation, and that any `c` elements generating the localized kernel modulo `q'` times it form a regular sequence.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00SC](https://stacks.math.columbia.edu/tag/00SC) | `Algebra.Generators.spanFinrank_ker_map_le_iff_exists_isRegular` | The equivalence of items (2) and (5) is the first conjunct, and the closing assertion of the lemma — that any `c` elements of `I_{𝔮'}` generating `I_{𝔮'}/𝔮'I_{𝔮'}` form a regular sequence — is the second. The five equivalent conditions themselves are `Algebra.Generators.tfae_isGlobalCompleteIntersection_away`, which carries this tag as well; this declaration is on the covering set for the closing assertion. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 III 4.6.1 | `Ideal.free_and_finrank_cotangent_of_isWeaklyRegular` | I/I² is free of rank d |
| SGA | 4½ Cycle 2.2.1 | `Ideal.free_and_finrank_cotangent_of_isWeaklyRegular` | partial |
| SGA | 7 VI 4.14 | `Ideal.free_and_finrank_cotangent_of_isWeaklyRegular` | partial |
| SGA | 3 III 4.6.1 | `Module.IsMaximalCohenMacaulay.tfae_spanFinrank_cotangent` | I/I² is free of rank d |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/CompleteIntersection/AtPrime/LocalCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
