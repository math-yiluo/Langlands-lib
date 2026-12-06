# The unramified locus at a prime after base change

Module `StacksFrontier.RingTheory.Unramified.LocusBaseChangeAtPrime`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Statement

Suppose A is a finite-type R-algebra and A′ is its pushout along `R → R′` in commutative rings, with the two compatible scalar towers. If `𝔮′ ⊂ A′` and `𝔮 ⊂ A` are prime and `𝔮′` contracts to `𝔮` under `A → A′`, then `A/R` is unramified at `𝔮` if and only if `A′/R′` is unramified at `𝔮′` (`Algebra.isUnramifiedAt_iff_isUnramifiedAt_of_isPushout`).

## Proof

The unramified locus is the complement of the support of differentials. Differentials commute with the pushout, and the support of the base change of the finite A-module `Ω_(A/R)` is the inverse image of its support. Neither algebra map is required to be flat.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 1.7.5 | `support_tensorProduct_eq_preimage_comap` | partial |
| EGA | IV 17.7.2 | `isUnramifiedAt_iff_isUnramifiedAt_of_isPushout` | (i), affine case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Unramified/LocusBaseChangeAtPrime.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
