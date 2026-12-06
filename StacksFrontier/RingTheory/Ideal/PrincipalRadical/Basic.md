# A principal radical ideal through height-one primes in dimension two

Module `StacksFrontier.RingTheory.Ideal.PrincipalRadical.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_nonzero_mem_isReduced_quotient_of_height_one_primes`: let R be a Noetherian local domain that is integrally closed, with `ringKrullDim R = 2`, and let `primes` be a finite set of prime ideals of height one. Then some nonzero `f` lies in every member of `primes` and `R ⧸ (f)` is reduced. For the empty set, `f = 1`.

For a nonempty set, the proof takes a common nonzero element f of the maximal ideal and extends it to a system of parameters `(f, g)` that stays one, with the same quotient length, under perturbation of f by elements of a power `𝔪^N`. The number of minimal primes of `(f + h)` is then bounded by that length, so a perturbation h inside `𝔪^N` and inside every member of `primes` maximizes it; these minimal primes all have height one. A second perturbation makes the element a uniformizer at each of them, that is, outside the second symbolic power, without changing the set of minimal primes, and in a normal domain this makes `(f)` radical.

The module docstring also announces a divisibility statement and a version for radical ideals of catenary rings of any dimension; the file does not contain them.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AXH](https://stacks.math.columbia.edu/tag/0AXH) | `exists_nonzero_mem_isReduced_quotient_of_height_one_primes` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 5.2.5 | `height_eq_one_of_mem_minimalPrimes_span_singleton` | more general |
| EGA | 0 16.3.1 | `mem_minimalPrimes_span_iff_height_one` | special case |
| EGA | IV 5.2.5 | `mem_minimalPrimes_span_iff_height_one` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Ideal/PrincipalRadical/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 54 declarations of the source file 29 are kept. The 25 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
